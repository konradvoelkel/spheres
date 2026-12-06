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
        self.next_sweep = clock() + window_s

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
            if t >= self.next_sweep:
                # At most one sweep per window: forget every key whose last event has left the
                # window, so memory follows the clients of the last window, and no call scans
                # the whole table again and again under a flood of addresses.
                stale = [
                    k
                    for k, v in self.events.items()
                    if not v or v[-1] <= t - self.window
                ]
                for k in stale:
                    del self.events[k]
                self.next_sweep = t + self.window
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
