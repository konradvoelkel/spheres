"""Sliding-window rate limits, checked and counted in one step under one lock (PLAYBOOK §3.6:
a limit that is checked, awaited, then counted is not a limit). Keys live in memory only."""

from __future__ import annotations

import threading
import time
from collections import defaultdict, deque
from collections.abc import Callable


class Limiter:
    def __init__(
        self,
        max_events: int,
        window_s: float,
        clock: Callable[[], float] = time.monotonic,
    ) -> None:
        self.max = max_events
        self.window = window_s
        self.clock = clock
        self.events: dict[str, deque[float]] = defaultdict(deque)
        self.lock = threading.Lock()

    def take(self, key: str) -> bool:
        """True and counted if under the limit; False and not counted otherwise."""
        with self.lock:
            t = self.clock()
            q = self.events[key]
            while q and q[0] <= t - self.window:
                q.popleft()
            if len(q) >= self.max:
                return False
            q.append(t)
            if (
                len(self.events) > 50_000
            ):  # keep memory bounded under a flood of addresses
                for k in [k for k, v in self.events.items() if not v][:10_000]:
                    del self.events[k]
            return True


class Limits:
    """Both a per-client and a global limit must pass; neither is counted unless both do."""

    def __init__(self, per_client: Limiter, overall: Limiter) -> None:
        self.per_client = per_client
        self.overall = overall
        self.lock = threading.Lock()

    def take(self, client: str) -> bool:
        with self.lock:
            if not self.per_client.take(client):
                return False
            if not self.overall.take("all"):
                # give the per-client slot back
                with self.per_client.lock:
                    self.per_client.events[client].pop()
                return False
            return True
