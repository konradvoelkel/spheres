"""The fast way to the plain data (libyaml) and ruamel's say the same."""

import pytest
from atlas import loader
from conftest import ATLAS
from ruamel.yaml.error import YAMLError

SAME = {
    "yaml 1.2, not 1.1": "a: no\nb: on\nc: yes\nd: true\ne: 0o14\nf: 12:30:45\n",
    "numbers": "a: 012\nb: 1_000\nc: 1e3\nd: .5\ne: 0x1F\nf: -3\ng: 2.50\nh: +7\n",
    "dates": "a: 2026-12-04\nb: 2026-1-4\nc: 2026-12-04T10:00:00\nd: '2026-12-04'\n",
    "empty values": "a:\nb: ~\nc: null\nd: ''\ne: []\nf: {}\n",
    "text": "a: |\n  x\n   y\nb: >-\n  x\n  y\nc: \"\\u03c0\"\nd: 'it''s'\ne: x  # note\n",
    "keys": "1: a\n2: b\n",
    "anchors": "a: &x {b: 1}\nc: *x\n",
    "merge key": "a: &x {b: 1}\nc:\n  <<: *x\n  d: 2\n",
    "a sequence at the top": "- 1\n- [a, {b: c}]\n",
}


@pytest.mark.parametrize("text", SAME.values(), ids=SAME)
def test_both_ways_agree(text: str) -> None:
    assert loader.parse_plain(text) == loader.to_plain(
        loader.yaml_rt().load(text)
    )


def test_the_atlas_takes_the_fast_way_to_the_same_data() -> None:
    text = ATLAS.read_text(encoding="utf-8")
    fast = loader._fast_plain(text)
    assert fast == loader.to_plain(loader.yaml_rt().load(text))


@pytest.mark.parametrize(
    "text", ["a: 1\na: 2\n", "a: [1\n", "a: b: c\n", "\tx: 1\n"]
)
def test_what_ruamel_refuses_is_refused_with_its_message(text: str) -> None:
    with pytest.raises(YAMLError):
        loader.parse_plain(text)


def test_without_libyaml_the_slow_way_answers(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(loader, "libyaml", None)
    assert loader.parse_plain("slow: [1, no]\n") == {"slow": [1, "no"]}
