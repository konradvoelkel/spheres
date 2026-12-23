"""Load data/atlas.yaml with ruamel (round-trip, so every node keeps its line number)."""

from __future__ import annotations

import datetime
import functools
import pickle
import re
from pathlib import Path
from typing import Any

from ruamel.yaml import YAML
from ruamel.yaml.comments import CommentedMap, CommentedSeq
from ruamel.yaml.resolver import implicit_resolvers

try:
    import yaml as libyaml
    from yaml import CSafeLoader
except ImportError:  # a server whose packages are older than this file: the slow way, the same data
    libyaml = None


def yaml_rt() -> YAML:
    y = YAML(typ="rt")
    y.preserve_quotes = True
    y.width = 4096
    y.indent(mapping=2, sequence=4, offset=2)
    y.representer.add_representer(
        type(None),
        lambda r, _d: r.represent_scalar("tag:yaml.org,2002:null", "null"),
    )
    return y


def load_rt(path: str | Path) -> Any:
    return yaml_rt().load(Path(path).read_text(encoding="utf-8"))


def to_plain(node: Any) -> Any:
    """Round-trip nodes -> plain dict/list/str/int/bool; dates -> ISO strings."""
    if isinstance(node, dict):
        return {str(k): to_plain(v) for k, v in node.items()}
    if isinstance(node, list):
        return [to_plain(v) for v in node]
    if isinstance(node, (datetime.datetime, datetime.date)):
        return node.isoformat()[:10]
    if isinstance(node, bool):
        return bool(node)
    if isinstance(node, int):
        return int(node)
    if isinstance(node, float):
        return float(node)
    if isinstance(node, str):
        return str(node)
    return node


# ---- the fast way to the plain data ----
# ruamel parses the atlas in 7 s, in Python; libyaml, in C, in 0.4 s. libyaml's syntax tree is turned into plain data
# here, by ruamel's rules for YAML 1.2. Whatever the atlas has no use for (a key twice, an anchor, a merge key, a tag, a
# number not in plain decimals, a time of day) and every syntax error go to ruamel, whose answer or message then counts.
_TAG = "tag:yaml.org,2002:"
_INT = re.compile(r"[-+]?(?:0|[1-9][0-9]*)")
_FLOAT = re.compile(r"[-+]?[0-9]+\.[0-9]+")
_DATE = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}")


class _NotPlain(Exception):
    """Something the fast way leaves to ruamel."""


@functools.cache
def _fast_loader() -> Any:
    """libyaml's loader with ruamel's rules for YAML 1.2 in place of its own for YAML 1.1 (`no` is a string)."""
    loader: Any = type("Yaml12Loader", (CSafeLoader,), {})
    loader.yaml_implicit_resolvers = {}
    for versions, tag, regexp, first in implicit_resolvers:
        if (1, 2) in versions:
            loader.add_implicit_resolver(tag, regexp, first)
    return loader


def _scalar(tag: str, text: str) -> Any:
    match tag.removeprefix(_TAG):
        case "str":
            return text
        case "null":
            return None
        case "bool":
            return text.lower() == "true"
        case "int" if _INT.fullmatch(text):
            return int(text)
        case "float" if _FLOAT.fullmatch(text):
            return float(text)
        case "timestamp" if _DATE.fullmatch(text):
            return datetime.date.fromisoformat(text).isoformat()
    raise _NotPlain(f"{tag} {text!r}")


def _plain_of(node: Any, seen: set[int]) -> Any:
    """A node of libyaml's syntax tree as plain data."""
    if isinstance(node, libyaml.ScalarNode):
        return _scalar(node.tag, node.value)
    if id(node) in seen:
        raise _NotPlain("an alias")
    seen.add(id(node))
    if node.tag == _TAG + "seq":
        return [_plain_of(v, seen) for v in node.value]
    if node.tag != _TAG + "map":
        raise _NotPlain(node.tag)
    out = {}
    for k, v in node.value:
        key = _plain_of(k, seen)
        if not isinstance(key, str) or key in out:
            raise _NotPlain(f"key {key!r}")
        out[key] = _plain_of(v, seen)
    return out


def _fast_plain(text: str) -> Any:
    """The text as plain data, by libyaml; `_NotPlain` where ruamel has to say."""
    if libyaml is None:
        raise _NotPlain("PyYAML is not installed")
    try:
        node = libyaml.compose(text, Loader=_fast_loader())
        if node is None:
            raise _NotPlain("an empty text")
        return _plain_of(node, set())
    except (libyaml.YAMLError, ValueError) as ex:
        raise _NotPlain(str(ex)) from ex


@functools.lru_cache(maxsize=4)
def _parsed(text: str) -> bytes:
    try:
        plain = _fast_plain(text)
    except _NotPlain:
        plain = to_plain(yaml_rt().load(text))
    return pickle.dumps(plain)


def parse_plain(text: str) -> Any:
    """The atlas's text as plain data, a fresh copy for every caller. Parsing takes 0.4 s (7 s without libyaml) and a copy 8 ms; a
    contribution's check, the weekly run and its gate ask for the same two texts about 15 times."""
    return pickle.loads(_parsed(text))


def load_plain(path: str | Path) -> Any:
    """A file as plain data: `to_plain(load_rt(path))`, faster."""
    return parse_plain(Path(path).read_text(encoding="utf-8"))


def line_of(root: Any, path: tuple[Any, ...]) -> int:
    """1-based line of the deepest node along `path` that exists in the round-trip tree."""
    node, line = root, 1
    for step in path:
        try:
            if isinstance(node, CommentedMap) and step in node:
                line = node.lc.key(step)[0] + 1
                node = node[step]
            elif (
                isinstance(node, CommentedSeq)
                and isinstance(step, int)
                and 0 <= step < len(node)
            ):
                line = node.lc.item(step)[0] + 1
                node = node[step]
            else:
                break
        except (AttributeError, KeyError, TypeError, IndexError):
            break
    return line


def format_path(plain: Any, path: tuple[Any, ...]) -> str:
    """entries[pi_3_2_of_s_2_1].citations[0].ref -- list items with an `id` are named by it."""
    out, node = "", plain
    for step in path:
        if isinstance(step, int):
            label = str(step)
            if (
                isinstance(node, list)
                and 0 <= step < len(node)
                and isinstance(node[step], dict)
                and "id" in node[step]
            ):
                label = str(node[step]["id"])
            out += f"[{label}]"
            node = (
                node[step]
                if isinstance(node, list) and 0 <= step < len(node)
                else None
            )
        else:
            out += ("." if out else "") + str(step)
            node = node.get(step) if isinstance(node, dict) else None
    return out
