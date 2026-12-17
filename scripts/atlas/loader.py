"""Load data/atlas.yaml with ruamel (round-trip, so every node keeps its line number)."""

from __future__ import annotations

import datetime
import functools
import pickle
from pathlib import Path
from typing import Any

from ruamel.yaml import YAML
from ruamel.yaml.comments import CommentedMap, CommentedSeq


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


@functools.lru_cache(maxsize=4)
def _parsed(text: str) -> bytes:
    return pickle.dumps(to_plain(yaml_rt().load(text)))


def parse_plain(text: str) -> Any:
    """The atlas's text as plain data, a fresh copy for every caller. Parsing takes 4 s and a copy 8 ms; a
    contribution's check, the weekly run and its gate ask for the same two texts about 15 times."""
    return pickle.loads(_parsed(text))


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
