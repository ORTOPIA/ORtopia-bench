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
    offsets=np.r_[0,np.cumsum(widths[:-1])]
    # A separate return service on each of the four first branches.
    src=offsets[1]+np.arange(widths[1])
    absolute=np.vstack([offsets[k+1]+rows for k,rows in enumerate(successors)]).astype("i4")
    # The fifth slot is absent on ordinary stations. At return origins it
    # is a genuine candidate with its own clock and positive ride duration.
    outbound=np.full((len(code),5),-1,dtype="i4")
    outbound[:,:4]=absolute
    outbound[src,4]=0
    return dict(
        line_index="Global station IDs, with origin 0 and destination sum(widths)-1. outbound[s,i] gives the destination of line slot i, -1 means absent. A continuing ride preserves its slot. Fresh visit clocks restart after alighting.",
        return_rule="At each return_from global station an extra terminating line goes back to the origin. Fresh independent wait Uniform[0,return_wait] and ride Uniform[1,return_end].",
        legs=legs,
        profiles=profiles,
        forward_lines=4,
        max_lines_per_station=5,
        deadline_numerator=37 if smoke else 71 if medium else 121,
        deadline_denominator=2,
        scope="Original continuous-time adaptive probability of arriving at the exact destination by deadline. Full continuous elapsed and remaining time, first distinct arrivals, arbitrary board/decline policies.",
        paper_difference="Forward subnetwork plus return lines with terminating services and through services that can be ridden onward or left for a fresh station visit. Explicit continuous wait and ride densities preserve elapsed-time conditioning and the true continuous deadline.",
    ), dict(
        outbound=outbound,
        widths=np.array(widths, "i4"),
        profile=np.array(code, "i2"),
        successor=np.vstack(successors),
        through=through,
        return_from=src,return_to=np.zeros(len(src),dtype="i4"),
        return_wait=rng.integers(2,6,len(src)),return_end=rng.integers(2,5,len(src)),
        wait=wait,
        short=short,
        short_end=short_end,
        slow=slow,
        slow_end=slow_end,
        short_numerator=p,
    )


def scope(d, a):
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import dijkstra,connected_components
    dest=len(a['outbound'])
    o=a['outbound']
    src,slot=np.where(o>=0)
    lengths=np.column_stack((a['short'][a['profile']],np.ones(dest)))[src,slot]
    if (np.any(o[src,slot]>dest) or np.any(lengths<=0) or
            not np.all(o[a['return_from'],4]==a['return_to'])):
        raise ValueError('Invalid line')
    # Parallel arcs into the terminal share a destination but have independent
    # travel laws. Reduce parallel arcs by min only for the reachability proof.
    arc_id=src.astype('i8')*(dest+1)+o[src,slot]
    arcs,j=np.unique(arc_id,return_inverse=True)
    times=np.full(len(arcs),np.inf)
    np.minimum.at(times,j.ravel(),lengths)
    graph=csr_matrix((times,(arcs//(dest+1),arcs%(dest+1))),shape=(dest+1,)*2)
    fwd=dijkstra(graph,indices=0)
    rev=dijkstra(graph.T,indices=dest)
    _,component=connected_components(graph,connection="strong")
    deadline=d["deadline_numerator"]/d["deadline_denominator"]
    deg=(o>=0).sum(axis=1)
    # Each service i has a decision for every NONEMPTY subset of
    # alternatives still waiting, with all such orders having positive
    # probability in an arbitrarily short fresh wait window.
    rows=deg*((1<<(deg-1))-1)
    if not np.all(fwd+rev<deadline):raise ValueError("Inaccessible station under deadline")
    return dict(reachable_stations=dest+1,return_lines=len(a["return_from"]),
                directed_service_count=len(src),within_deadline_slack=float(np.min(deadline-fwd-rev)),
                origin_scc=int((component==component[0]).sum()),
                board_or_continue_functions=int(rows.sum()),
                through_service_connections=int(a["through"].sum()))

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
        reachable_returns=diagnostic["origin_scc"]>1 and diagnostic["return_lines"]>0,
        supported_arrival_decisions=bool(
            diagnostic["board_or_continue_functions"] > 1_000_000
            if d["legs"] > 8
            else (
                diagnostic["board_or_continue_functions"] > 10_000
                if d["legs"] > 4
                else diagnostic["board_or_continue_functions"] > 28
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
