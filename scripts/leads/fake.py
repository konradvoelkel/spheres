"""A stand-in for the Anthropic client in tests and dry runs of the weekly run (after
`service/fake_claude.py`): answers triage, draft and review requests by the task named in the system
prompt, costs a fixed small amount, never touches the network.

Defaults: the triage reads every arXiv lead it is shown; a draft adds the paper as a reference
(unverified); the review approves. Tests pass their own answers (text or a function of the request)
and stop reasons per task.
"""

from __future__ import annotations

import json
import re
from collections.abc import Callable, Mapping
from types import SimpleNamespace as NS
from typing import Any

Answer = str | Callable[[Mapping[str, Any]], str]
_TASK = re.compile(r"<task>(\w+)</task>")
_LEAD_KEY = re.compile(r'"key": "(arxiv:[^"]+)"')
_PAPER = re.compile(r'<paper arxiv="([^"]+)" title="([^"]*)"')


def task_of(request: Mapping[str, Any]) -> str:
    m = _TASK.search(str(request["system"][0]["text"]))
    return m.group(1) if m else "?"


def user_text(request: Mapping[str, Any]) -> str:
    return "\n".join(
        str(b.get("text", ""))
        for m in request["messages"]
        if m["role"] == "user"
        for b in m["content"]
        if isinstance(b, dict) and b.get("type") == "text"
    )


def default_triage(request: Mapping[str, Any]) -> str:
    keys = _LEAD_KEY.findall(user_text(request))
    return json.dumps(
        {
            "decisions": [
                {
                    "key": k,
                    "decision": "read",
                    "reason": "fake: read everything",
                }
                for k in keys
            ]
        }
    )


def default_draft(request: Mapping[str, Any]) -> str:
    m = _PAPER.search(user_text(request))
    aid, title = (m.group(1), m.group(2)) if m else ("2612.00000", "Unknown")
    rid = "FakeLeads" + re.sub(r"\W", "", aid)
    return f"""Read the paper.

```yaml
changes:
  - action: add
    collection: references
    item:
      id: {rid}
      type: article
      authors: [A. Fake]
      title: {json.dumps(title)}
      year: 2026
      arxiv: '{aid}'
```

```read-log
[]
```

## Notes
- fake draft: the paper as a reference only.
"""


def default_review(request: Mapping[str, Any]) -> str:
    names = (
        "sources_and_locators",
        "values",
        "verification_levels",
        "status",
        "disagreements",
        "references",
        "scope",
        "size",
    )
    return json.dumps(
        {
            "verdict": "approve",
            "checks": [
                {"name": n, "ok": True, "detail": "fake"} for n in names
            ],
            "items": [],
            "reasons": [],
        }
    )


DEFAULTS: Mapping[str, Answer] = {
    "triage": default_triage,
    "draft": default_draft,
    "review": default_review,
}


class _Stream:
    def __init__(self, msg: NS) -> None:
        self.msg = msg

    def __enter__(self) -> _Stream:
        return self

    def __exit__(self, *a: object) -> None:
        return None

    def get_final_message(self) -> NS:
        return self.msg


class FakeClaude:
    def __init__(
        self,
        answers: Mapping[str, Answer] | None = None,
        stop: Mapping[str, str] | None = None,
    ) -> None:
        self.answers = {**DEFAULTS, **(answers or {})}
        self.stop = dict(stop or {})
        self.calls: list[dict[str, Any]] = []
        self.beta = NS(messages=NS(stream=self._stream))

    def _stream(self, **kw: Any) -> _Stream:
        self.calls.append(kw)
        task = task_of(kw)
        a = self.answers.get(task, "")
        text = a(kw) if callable(a) else a
        usage = NS(
            input_tokens=2000,
            output_tokens=1000,
            cache_read_input_tokens=0,
            cache_creation_input_tokens=10000,
            iterations=[],
        )
        return _Stream(
            NS(
                model=kw["model"],
                stop_reason=self.stop.get(task, "end_turn"),
                usage=usage,
                content=[NS(type="text", text=text)],
            )
        )

    def tasks(self) -> list[str]:
        return [task_of(c) for c in self.calls]
