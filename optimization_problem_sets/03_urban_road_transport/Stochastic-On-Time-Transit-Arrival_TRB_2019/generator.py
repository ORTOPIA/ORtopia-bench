#!/usr/bin/env python3
"""P0503 · 按到车信息选择候车或乘车以提高准点到达概率

Generate checked inputs with --scale large --seed 42 --out NEW_DIRECTORY.
The --suite and one-case commands use the same mathematical construction.
"""
from __future__ import annotations
import numpy as np


def _draw(rng, smoke, medium=False):
    widths = (
        [1, 4, 8, 8, 1]
        if smoke
        else (
            [1, 4, 16, 64, 256, 256, 256, 256, 1]
            if medium
            else [1, 4, 16, 64, 256, 1024, 4096] + [8192] * 7 + [1]
        )
    )
    legs = len(widths) - 1
    profiles = 3 if smoke else 10 if medium else 20
    # Each line is continuous on independently sampled intervals measured in
    # minutes. At a fresh visit the wait law is Uniform[0,b]. A ride is an
    # independent mixture of two wide uniform laws; a deadline cuts these supports.
    wait = rng.integers(3, 10, (profiles, 4), dtype="i2")
    short = rng.integers(1, 4, (profiles, 4), dtype="i2")
    short_end = short + rng.integers(1, 4, (profiles, 4), dtype="i2")
    slow = short_end + rng.integers(1, 5, (profiles, 4), dtype="i2")
    slow_end = slow + rng.integers(2, 6, (profiles, 4), dtype="i2")
    p = rng.integers(2, 7, (profiles, 4), dtype="i2")
    code = []
    successors = []
    for k, (w, nxt) in enumerate(zip(widths, widths[1:])):
        code.extend(rng.integers(0, profiles, w).tolist())
        if nxt == 1:
            row = np.zeros((w, 4), "i4")
        else:
            perm = rng.permutation(nxt)
            if nxt > w:
                idx = (4 * np.arange(w)[:, None] + np.arange(4)) % nxt
            else:
                idx = (np.arange(w)[:, None] + rng.choice(nxt, 4, replace=False)) % nxt
            row = perm[idx].astype("i4")
        successors.append(row)
    through = np.vstack(
        [
            (
                (rng.random((w, 4)) < 0.35).astype("u1")
                if w == widths[k + 1] and k + 1 < legs
                else np.zeros((w, 4), "u1")
            )
            for k, w in enumerate(widths[:-1])
        ]
    )
    return dict(
        legs=legs,
        profiles=profiles,
        lines_per_station=4,
        deadline_numerator=37 if smoke else 71 if medium else 121,
        deadline_denominator=2,
        scope="Original continuous-time adaptive probability of arriving at the exact destination by deadline. Full continuous elapsed and remaining time, first distinct arrivals, arbitrary board/decline policies.",
        paper_difference="Synthetic layered network with terminating services and through services that can be ridden onward or left for a fresh station visit. Explicit continuous wait and ride densities preserve elapsed-time conditioning and the true continuous deadline.",
    ), dict(
        widths=np.array(widths, "i4"),
        profile=np.array(code, "i2"),
        successor=np.vstack(successors),
        through=through,
        wait=wait,
        short=short,
        short_end=short_end,
        slow=slow,
        slow_end=slow_end,
        short_numerator=p,
    )


def scope(d, a):
    widths = a["widths"]
    start = np.r_[0, np.cumsum(widths[:-1])]
    reachable = np.array([True])
    states = 0
    for k, w in enumerate(widths[:-1]):
        if not np.all(reachable):
            raise ValueError("Unreachable transit stations")
        nxt = a["successor"][start[k] : start[k + 1]]
        reachable = np.zeros(widths[k + 1], bool)
        reachable[nxt.ravel()] = True
        states += int(w)
    # Downstream-equivalent stations can be combined for the certificate.
    # Count only distinct recursive descriptions, excluding terminal-adjacent stations.
    child = np.zeros(1, "i4")
    unique = 0
    for k in reversed(range(d["legs"])):
        ids = slice(start[k], start[k + 1])
        features = np.column_stack((a["profile"][ids], child[a["successor"][ids]], a["through"][ids]))
        codes, child = np.unique(features, axis=0, return_inverse=True)
        if k + 1 < d["legs"]:
            unique += len(codes)
    rows = 28 * unique
    return dict(
        reachable_stations=states,
        distinct_nonterminal_station_subtrees_excluding_last_layer=unique,
        supported_board_or_continue_functions=rows,
        independent_board_inequalities=rows,
        full_time_domain="continuous elapsed and remaining time",
        arrivals_per_station_with_wait_or_board=28,
        through_service_connections=int(a["through"].sum()),
    )


def structure(d, a):
    # Every line can arrive first, and board-or-wait decisions depend on timing.
    diagnostic = scope(d, a)
    deadline = d["deadline_numerator"] / d["deadline_denominator"]
    start = np.r_[0, np.cumsum(a["widths"][:-1])]
    # A passenger may start a fresh visit at each transfer. Follow line 0
    # on the positive-probability event that it always arrives first.
    # Its wait support extends to the shortest upper wait bound. The sum
    # of those widths bridges every fast/slow gap on this path.
    station = 0
    min_path = max_path = wait_width = max_gap = 0
    for k in range(d["legs"]):
        row = start[k] + station
        profile = a["profile"][row]
        min_path += int(a["short"][profile, 0])
        max_path += int(a["slow_end"][profile, 0])
        wait_width += int(a["wait"][profile].min())
        max_gap = max(max_gap, int(a["slow"][profile, 0] - a["short_end"][profile, 0]))
        station = a["successor"][row, 0]
    return dict(
        overlapping_wait_laws=bool(np.all(a["wait"] > 0) and np.any(np.ptp(a["wait"], axis=1) > 0)),
        two_ride_components=bool(
            np.all(a["short"] < a["short_end"])
            and np.all(a["short_end"] < a["slow"])
            and np.all(a["slow"] < a["slow_end"])
        ),
        deadline_cuts_travel_law=bool(
            wait_width > max_gap and min_path < deadline < max_path + wait_width
        ),
        continuing_services=bool(diagnostic["through_service_connections"] > 0),
        distinct_decisions=bool(
            diagnostic["independent_board_inequalities"] > 1_000_000
            if d["legs"] > 8
            else (
                diagnostic["independent_board_inequalities"] > 10_000
                if d["legs"] > 4
                else diagnostic["independent_board_inequalities"] > 28
            )
        ),
    )


PROBLEM = "P0503"
EXTENSION = False
SCOPE = "Original continuous-time adaptive probability of arriving at the exact destination by deadline. Full continuous elapsed and remaining time, first distinct arrivals, arbitrary board/decline policies."
DIFFERENCE = ""
RETIRED_OPTIONS = {}


def _shared():
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    return shared


def _model():
    from types import SimpleNamespace

    return SimpleNamespace(**globals())


def generate(seed, scale="large", *, size=None):
    """Generate and validate a fresh input. Returns the description and its numeric arrays."""
    return _shared().generate(_model(), seed, scale, size=size)


if __name__ == "__main__":
    _shared().main(_model())
