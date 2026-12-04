"""A stand-in for the Anthropic client in tests and local runs: answers every drafting request with a
fixed contribution, costs nothing, never touches the network."""

from __future__ import annotations

from types import SimpleNamespace as NS
from typing import Any

ANSWER = """I read the cited source.

```yaml
changes:
  - action: add
    collection: references
    item:
      id: FakeRef2026
      type: article
      authors: [A. Author]
      title: A fake source for tests
      year: 2026
```

## Notes for the moderator
- Source read: none (fake client)
- Found at: not found
- Confidence and open points: this is the test double.
"""


class _Stream:
    def __init__(self, text: str, calls: list[dict[str, Any]]) -> None:
        self.text = text
        self.calls = calls

    def __enter__(self) -> _Stream:
        return self

    def __exit__(self, *a: object) -> None:
        return None

    def get_final_message(self) -> NS:
        usage = NS(
            input_tokens=1000,
            output_tokens=500,
            cache_read_input_tokens=0,
            cache_creation_input_tokens=30000,
            server_tool_use=NS(web_search_requests=0, web_fetch_requests=1),
            iterations=[],
        )
        return NS(
            model="claude-opus-5-5",
            stop_reason="end_turn",
            usage=usage,
            content=[NS(type="text", text=self.text)],
        )


class FakeClient:
    def __init__(self, text: str = ANSWER) -> None:
        self.calls: list[dict[str, Any]] = []
        self.text = text
        self.beta = NS(messages=NS(stream=self._stream))

    def _stream(self, **kw: Any) -> _Stream:
        self.calls.append(kw)
        return _Stream(self.text, self.calls)
