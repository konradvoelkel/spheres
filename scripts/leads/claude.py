"""One call to Claude for the weekly run (research/leads-pipeline.md §4, §5, §7): booked in the
project's ledger against the daily cap before it is made, settled at its real cost after, bounded by
the run's own budget. Streaming, adaptive thinking, server-side fallbacks, as `service/drafting.py`.

The client is passed in: `anthropic.Anthropic` on the server, `leads.fake.FakeClaude` in tests and dry
runs. Nothing here reads a key; `anthropic_client` reads it from a file only the unit can read.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Protocol

import deal

SONNET = "claude-sonnet-5-5"
OPUS = "claude-opus-5-5"
BETAS = ["server-side-fallback-2026-07-01"]
# list prices per token (input, output); cache writes 1.25x input, cache reads 0.1x input
PRICES: Mapping[str, tuple[float, float]] = {
    SONNET: (2 / 1e6, 10 / 1e6),
    OPUS: (4 / 1e6, 20 / 1e6),
}
# what a call books before it is made (its worst case, §7)
BOOKING: Mapping[str, float] = {"triage": 0.50, "draft": 1.00, "review": 2.50}
MAX_RESUMES = 2
LEDGER_SUBMISSION = (
    0  # ledger rows of this pipeline carry submission 0 (no reader submission)
)


class OverBudget(Exception):
    """The daily cap or the run's budget refuses the call; nothing was sent."""


class Ledger(Protocol):
    def reserve(
        self, cap: float, amount: float, submission: int, model: str
    ) -> int | None: ...

    def settle(
        self,
        lid: int,
        dollars: float,
        usage: dict[str, Any],
        note: str | None = None,
    ) -> None: ...


@dataclass(frozen=True)
class Answer:
    text: str
    stop_reason: str
    model: str
    dollars: float
    usage: Mapping[str, int]
    fallback: bool = False

    @property
    def refused(self) -> bool:
        return self.stop_reason == "refusal"

    @property
    def complete(self) -> bool:
        return self.stop_reason == "end_turn" and bool(self.text.strip())


@deal.pre(lambda usage, model: model in PRICES)
@deal.ensure(lambda usage, model, result: result[0] >= 0)
def cost_of(usage: Any, model: str) -> tuple[float, dict[str, int]]:
    """Dollars and token counts of one response (thinking tokens are output tokens)."""

    def g(k: str) -> int:
        return int(getattr(usage, k, None) or 0)

    u = {
        "input_tokens": g("input_tokens"),
        "output_tokens": g("output_tokens"),
        "cache_read": g("cache_read_input_tokens"),
        "cache_write": g("cache_creation_input_tokens"),
    }
    p_in, p_out = PRICES[model]
    dollars = (
        u["input_tokens"] * p_in
        + u["output_tokens"] * p_out
        + u["cache_read"] * p_in * 0.1
        + u["cache_write"] * p_in * 1.25
    )
    return round(dollars, 4), u


def _fell_back(msg: Any) -> bool:
    return any(
        getattr(b, "type", None) == "fallback" for b in msg.content
    ) or any(
        getattr(i, "type", None) == "fallback_message"
        for i in (getattr(msg.usage, "iterations", None) or [])
    )


@dataclass
class Budget:
    """The run's spending: every call books in the shared ledger (the project's daily cap) and is
    bounded by the run's own budget."""

    ledger: Ledger
    cap: float
    run_budget: float
    spent: float = 0.0
    calls: list[dict[str, Any]] = field(default_factory=list)

    def call(
        self,
        client: Any,
        *,
        kind: str,
        model: str,
        effort: str,
        system: Sequence[Mapping[str, Any]],
        content: Sequence[Mapping[str, Any]],
        max_tokens: int,
        schema: Mapping[str, Any] | None = None,
    ) -> Answer:
        booking = BOOKING[kind]
        if self.spent + booking > self.run_budget + 1e-9:
            raise OverBudget(
                f"{kind}: the run's budget (${self.run_budget:.2f}) would be passed"
            )
        lid = self.ledger.reserve(self.cap, booking, LEDGER_SUBMISSION, model)
        if lid is None:
            raise OverBudget(
                f"{kind}: today's ${self.cap:.2f} for Claude is used up"
            )
        dollars, usage, note = 0.0, {}, None
        try:
            answer = _converse(
                client, model, effort, system, content, max_tokens, schema
            )
            dollars, usage = answer.dollars, dict(answer.usage)
            note = f"leads {kind}: {answer.stop_reason}"
            return answer
        except Exception as ex:
            # money may have flowed: keep the worst case booked (as service/drafting.py)
            dollars = max(dollars, booking)
            note = f"leads {kind}: {type(ex).__name__}"[:500]
            raise
        finally:
            self.ledger.settle(lid, dollars, usage, note)
            self.spent += dollars
            self.calls.append(
                {"kind": kind, "model": model, "dollars": dollars, **usage}
            )


def _converse(
    client: Any,
    model: str,
    effort: str,
    system: Sequence[Mapping[str, Any]],
    content: Sequence[Mapping[str, Any]],
    max_tokens: int,
    schema: Mapping[str, Any] | None,
) -> Answer:
    messages: list[dict[str, Any]] = [
        {"role": "user", "content": list(content)}
    ]
    output_config: dict[str, Any] = {"effort": effort}
    if schema is not None:
        output_config["format"] = {
            "type": "json_schema",
            "schema": dict(schema),
        }
    total = 0.0
    usage: dict[str, int] = {}
    fallback = False
    msg: Any = None
    for attempt in range(MAX_RESUMES + 1):
        with client.beta.messages.stream(
            model=model,
            max_tokens=max_tokens,
            betas=BETAS,
            fallbacks="default",
            thinking={"type": "adaptive"},
            output_config=output_config,
            system=list(system),
            messages=messages,
        ) as stream:
            msg = stream.get_final_message()
        d, u = cost_of(msg.usage, model)
        total += d
        usage = {k: usage.get(k, 0) + v for k, v in u.items()}
        fallback = fallback or _fell_back(msg)
        if msg.stop_reason == "pause_turn" and attempt < MAX_RESUMES:
            messages.append({"role": "assistant", "content": msg.content})
            continue
        break
    text = "".join(
        b.text for b in msg.content if getattr(b, "type", None) == "text"
    )
    return Answer(
        text=text if msg.stop_reason != "refusal" else "",
        stop_reason=str(msg.stop_reason),
        model=str(msg.model),
        dollars=round(total, 4),
        usage=usage,
        fallback=fallback,
    )


def anthropic_client(key_file: Path) -> Callable[[], Any]:
    """The real client, made only when a call is due; the key comes from a credential file."""

    def make() -> Any:
        import anthropic

        key = key_file.read_text(encoding="utf-8").strip()
        return anthropic.Anthropic(api_key=key, max_retries=2, timeout=900)

    return make
