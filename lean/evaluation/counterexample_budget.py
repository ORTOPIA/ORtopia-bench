"""Referee-side limit on deterministic counterexample search."""
import os


def get_budget():
    raw = os.environ.get("RCO_COUNTEREXAMPLE_BUDGET", "32")
    if raw.isascii() and raw.isdecimal() and len(raw) <= 2 and 1 <= int(raw) <= 32:
        return int(raw)
    raise ValueError("RCO_COUNTEREXAMPLE_BUDGET must be an integer from 1 to 32")
