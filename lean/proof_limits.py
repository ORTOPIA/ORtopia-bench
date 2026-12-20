"""Wall-clock limits shared by the plan evaluator and the Lean subprocesses."""
from contextlib import contextmanager
from contextvars import ContextVar
import os
import subprocess
from time import monotonic

LEAN_OPTIONS = ("-DmaxHeartbeats=0", "-DsynthInstance.maxHeartbeats=0")
PROOF_SECONDS = 3600
_deadline = ContextVar("ortopia_proof_deadline", default=None)


@contextmanager
def proof_window():
    """One wall-clock allowance per submission, independent of other batch workers."""
    outer = _deadline.get()
    end = monotonic() + PROOF_SECONDS
    if outer is not None:
        end = min(end, outer)
    token = _deadline.set(end)
    try:
        yield
    finally:
        _deadline.reset(token)


def expired():
    end = _deadline.get()
    return end is not None and monotonic() >= end


def timeout_seconds(override=None):
    """Inside the public evaluator all Lean invocations share the same deadline."""
    end = _deadline.get()
    if end is not None:
        remaining = end - monotonic()
        if remaining <= 0:
            raise subprocess.TimeoutExpired("lean", PROOF_SECONDS)
        return remaining
    # Standalone tooling may request a shorter diagnostic run.
    if override is None:
        try:
            override = int(os.environ.get("RCO_LEAN_TIMEOUT_SECONDS", str(PROOF_SECONDS)))
        except ValueError:
            raise ValueError("RCO_LEAN_TIMEOUT_SECONDS must be a nonnegative integer") from None
    if override < 0:
        raise ValueError("Lean timeout cannot be negative")
    return min(override or PROOF_SECONDS, PROOF_SECONDS)
