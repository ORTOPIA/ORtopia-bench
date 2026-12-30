"""P0495 small and medium. Execute every dispatch and relocation branch."""

from collections import defaultdict
from copy import deepcopy
from decimal import Decimal
from fractions import Fraction, Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import factorial
from pathlib import Path
import base64
import heapq
import itertools
import json
import math
import sys
import zlib


def ensure_positive_root(servers, waiting, reliability, digits=24):
    m, b, eta = servers, waiting, F(reliability)
    assert isinstance(m, int) and m >= 1 and isinstance(b, int) and b >= 0 and 0 < eta < 1
    co = [(m - k) * factorial(m) * m**b // factorial(k) for k in range(m)]
    # sign of (16)'s left side minus its threshold at x / den, x>0.
    degree = m + b + 1
    den = 10**digits
    coeffs = [(eta.denominator - eta.numerator) * c * den ** (degree - k) for k, c in enumerate(co)]

    def sign(x):
        val = 0
        for c in reversed(coeffs):
            val = val * x + c
        return val - eta.denominator * x**degree

    a = 0
    c = m * den
    while sign(c) > 0:
        c *= 2
    while c - a > 1:
        mid = (a + c) // 2
        if sign(mid) > 0:
            a = mid
        else:
            c = mid
    assert sign(a) >= 0 and sign(c) <= 0
    return F(a, den), F(c, den)


@lru_cache(maxsize=4096)
def mixtures(capacity, occupancy, waiting, reliability):
    """(lower, upper, lower-end prefix, upper-end prefix, upper-end weight)."""
    assert 1 <= occupancy <= capacity
    bounds = {i: root(i, waiting, reliability) for i in range(1, capacity + 1)}
    results = []
    for low in range(1, occupancy + 1):
        for high in range(occupancy, capacity + 1):
            if low == high:
                weight = F(0)
            else:
                weight = F(occupancy - low, high - low)
            a = (1 - weight) * bounds[low][0] + weight * bounds[high][0]
            b = (1 - weight) * bounds[low][1] + weight * bounds[high][1]
            results.append((a, b, low, high, weight))
    return results


root = lru_cache(maxsize=512)(ensure_positive_root)


def best_relocation(
    arrival,
    service,
    idle,
    capacities,
    zone_time,
    flow_cost,
    theta,
    reliability="1/2",
    waiting=0,
    minimum_w=0,
):
    """Return the exact optimum on this event (or an exhausted-domain certificate).

    All time and rate data may be rationals/strings. minimum_w=0 permits
    zero interzone/diagonal flows; minimum_w=1 uses strictly positive Z+.
    The four X choices and every reachable final integer split are checked.
    """
    rates = list(map(F, arrival))
    mu = list(map(F, service))
    theta = F(theta)
    idle = list(idle)
    capacities = list(capacities)
    assert len(idle) == len(capacities) == len(mu) == len(rates) == 2
    assert all(isinstance(i, int) and i >= 0 for i in idle + capacities)
    assert min(rates + mu + [theta]) >= 0 and minimum_w in (0, 1)
    times = [[F(v) for v in row] for row in zone_time]
    r = [[F(v) for v in row] for row in flow_cost]
    assert min(v for row in r for v in row) >= 0
    winner = None
    stats = {
        "reachable_splits": 0,
        "assignments_considered": 0,
        "feasible_assignments": 0,
        "precision_indeterminate": 0,
    }
    B = sum(idle)
    q = minimum_w
    for n0 in range(max(0, B - capacities[1]), min(capacities[0], B) + 1):
        z = [n0, B - n0]
        # Minimal flow for a given split: mandatory base plus net transfer.
        w = [[q, q + max(0, idle[0] - n0)], [q + max(0, n0 - idle[0]), q]]
        if any(sum(w[j]) > idle[j] for j in range(2)):
            continue
        assert [idle[j] - sum(w[j]) + w[0][j] + w[1][j] for j in range(2)] == z
        stats["reachable_splits"] += 1
        move = theta * sum(r[i][j] * w[i][j] for i in range(2) for j in range(2))
        for assign in product(range(2), repeat=2):
            stats["assignments_considered"] += 1
            mixes = []
            bounds = []
            for j in range(2):
                if j not in assign:
                    # An integer prefix establishes (6) at zero assigned load.
                    mixes.append((z[j], z[j], F(0)))
                    bounds.append(F(0))
                    continue
                if z[j] == 0:
                    break
                load = sum((rates[i] for i in range(2) if assign[i] == j), F(0))
                candidates = mixtures(capacities[j], z[j], int(waiting), F(reliability))
                best = max(candidates, key=lambda row: row[0])
                if load > mu[j] * best[0]:
                    if load <= mu[j] * max(c[1] for c in candidates):
                        stats["precision_indeterminate"] += 1
                    break
                mixes.append(best[2:])
                bounds.append(mu[j] * best[0] - load)
            if len(mixes) != 2:
                continue
            obj = move + sum(rates[i] * times[i][assign[i]] for i in range(2))
            stats["feasible_assignments"] += 1
            if winner is not None and obj >= winner[0]:
                continue
            ys = []
            for limit, (low, high, p) in zip(capacities, mixes):
                ys.append(
                    [
                        str(F(int(m <= low)) * (1 - p) + int(m <= high) * p)
                        for m in range(1, limit + 1)
                    ]
                )
            assert [sum(map(F, row)) for row in ys] == z
            x = [[int(t == j) for j in range(2)] for t in assign]
            winner = (
                obj,
                dict(
                    X=x,
                    Y=ys,
                    W=w,
                    D=[sum(col) for col in zip(*w)],
                    S=list(map(sum, w)),
                    resulting_units=z,
                    queue_capacity_surplus_at_least=list(map(str, bounds)),
                ),
            )
    if stats["precision_indeterminate"]:
        raise ArithmeticError("Exact queue comparison needs narrower isolating intervals")
    return dict(
        status="proven_optimal" if winner else "proven_infeasible",
        objective=str(winner[0]) if winner else None,
        optimum=winner[1] if winner else None,
        minimum_W=minimum_w,
        coverage=stats,
    )


def reserved_units(d):
    # Each descriptor represents distinct available vehicles at the specified
    # home, with lexicographically later IDs than the explicitly listed cars.
    groups = d.get("parked_fleet")
    if groups is None:
        return [0, 0]
    if not isinstance(groups, list) or len(groups) != 2:
        raise ValueError("Invalid parked fleet")
    counts = []
    for z, item in enumerate(groups):
        prefix = "zz_reserved_" + str(z) + "_"
        if (
            set(item) != {"id_prefix", "count", "location"}
            or item["id_prefix"] != prefix
            or item["location"] != d["graph"]["home"][z]
            or type(item["count"]) is not int
            or item["count"] < 1
            or any(v["id"] >= prefix for v in d["fleet"])
        ):
            raise ValueError("Invalid physical fleet ID or home")
        counts.append(item["count"])
    return counts


def parked_representatives(d, vehicles):
    """Every parked dispatch candidate ties an earlier physical idle car."""
    if "parked_fleet" not in d:
        return
    reserved_units(d)
    for home in d["graph"]["home"]:
        location = F(d["graph"]["nodes"][home]["xy"][0])
        if not any(
            F(v["x"]) == location
            and not v["aboard"]
            and not v["jobs"]
            and not v["route"]
            and v["relocating"] is None
            for v in vehicles.values()
        ):
            raise ValueError("A parked fleet needs another explicit dispatch representative")


def fleet_optimum(idle, caps, times, cost, theta, rates, mu, reliability, waiting, q):
    import math

    eta = F(reliability)
    if waiting != 0 or not 0 < eta < 1 or any(rate < 0 for rate in rates) or min(mu) <= 0:
        raise ValueError("Unsupported queue inputs")
    if (
        min(x for r in times for x in r) < 0
        or any(times[i][i] != 0 for i in (0, 1))
        or min(x for row in cost for x in row) < 0
        or F(theta) < 0
    ):
        raise ValueError("No valid self-assignment lower bound")
    for j, count in enumerate(idle):
        if not 2 * q <= count <= caps[j] or count < 1:
            raise ValueError("Unavailable vehicle at the requested position")
        # At b=0 the m-1 term in (16) is m/x^2. This proves
        # rho_m >= floor(sqrt((1-eta)m)) without computing a factorial.
        x = math.isqrt(int((1 - eta) * count))
        if rates[j] > mu[j] * x:
            raise ValueError("Prefix failed its certified original queue inequality")
    objective = F(theta) * q * sum(map(sum, cost))
    runs = [
        [{"length": count, "value": "1"}, {"length": cap - count, "value": "0"}]
        for count, cap in zip(idle, caps)
    ]
    return dict(
        status="proven_optimal",
        objective=str(objective),
        minimum_W=q,
        optimum=dict(
            X=[[1, 0], [0, 1]],
            Y=[{"runs": [r for r in row if r["length"]]} for row in runs],
            W=[[q, q], [q, q]],
            D=[2 * q] * 2,
            S=[2 * q] * 2,
            resulting_units=idle,
        ),
        certificate="Identity assignments attain the nonnegative travel lower bound; every W equals the original integer-domain floor.",
    )


class World:
    def __init__(self, d, sign, minimum_w):
        self.d = d
        self.sign = sign
        self.wmin = minimum_w
        self.t = F(0)
        self.h = 0
        gr = d["graph"]
        self.nodes = gr["nodes"]
        self.xy = {k: F(x["xy"][0]) for k, x in self.nodes.items()}
        self.dir = list(map(F, gr["road_time_per_unit_right_left"]))
        self.walk = F(gr["walk_time_multiplier"])
        self.trains = {(s["entry"], s["exit"]): s for s in d["transit"]}
        if "rho_root_enclosures" in d["queue"]:
            for limit, row in zip(d["relocation"]["limits"], d["queue"]["rho_root_enclosures"]):
                assert len(row) == limit
                for m, pair in enumerate(row, 1):
                    assert tuple(map(F, pair)) == ensure_positive_root(
                        m, d["queue"]["b"], F(d["queue"]["eta"])
                    )
        self.delta = F(d["policy"]["delta"])
        self.nowhere = F(10) ** 60
        self.fleet = {
            v["id"]: {
                "id": v["id"],
                "x": self.xy[v["location"]],
                "jobs": {},
                "aboard": set(),
                "route": [],
                "relocating": None,
            }
            for v in d["fleet"]
        }
        self.gamma = F(d["dispatch"]["gamma"])
        self.beta = F(d["dispatch"]["beta"])
        self.cap = d["passenger_capacity"]
        self.radius = F(d["dispatch"]["nearby_road_time"])
        self.heap = []
        self.seq = itertools.count()
        self.queue = []
        self.log = []
        self.moves = []
        self.operations = []
        self.rail = []
        self.project = {}
        self.finished = {}
        self.alloc = {}
        self.od = {}
        self.halt = None
        for item in d["demand"]["events"]:
            self.push(F(item["arrival"]), "new", dict(item, root=item["id"]))
        self.bybin = defaultdict(lambda: [{"at": [], "served": []} for _ in range(2)])
        for block in d["history"]:
            b = math.floor(F(block["start"]) / self.delta)
            for job in block["trips"]:
                z = self.nodes[job["origin"]]["zone"]
                self.bybin[b][z]["at"].append(self.xy[job["origin"]])
                self.bybin[b][z]["served"].append(F(job["dropoff"]) - F(job["pickup"]))

    def push(self, t, kind, data):
        heapq.heappush(self.heap, (t, next(self.seq), kind, data))

    def road(self, a, b):
        return abs(b - a) * self.dir[int(b < a)]

    def zone(self, x):
        return min(range(2), key=lambda z: (abs(x - self.xy[self.d["graph"]["home"][z]]), z))

    def trip(self, a, b):
        return self.road(self.xy[a], self.xy[b])

    def train(self, a, b, ready):
        s = self.trains[a, b]
        h = F(s["headway"])
        phase = F(s["phase"])
        departure = phase + max(0, math.ceil((ready - phase) / h)) * h
        return departure, departure + F(s["in_train"]), h / 2 + F(s["in_train"])

    def times(self, v, jobs, route, partial=False):
        x = v["x"]
        t = self.t
        aboard = set(v["aboard"])
        picked = {}
        dropped = {}
        passenger = F(0)
        for j, action in route:
            job = jobs[j]
            y = self.xy[job["o"] if action == "p" else job["d"]]
            t += self.road(x, y)
            x = y
            if action == "p":
                if j in aboard or len(aboard) >= self.cap:
                    return None
                t = max(t, job.get("ready", job["requested"]))
                aboard.add(j)
                picked[j] = t
            elif j in aboard:
                aboard.remove(j)
                dropped[j] = t
                passenger += t - job["requested"]
            elif not partial:
                return None
        if aboard:
            return None
        length = t - self.t
        cost = self.gamma * length + (1 - self.gamma) * (self.beta * length**2 + passenger)
        return (cost, length, picked, dropped)

    def route(self, v, jobs):
        # Exact shortest open Hamiltonian route on this directed line: visit
        # the two extreme drop-off points in either order, taking points on
        # first passage. Resolve ties deterministically by stop identifier.
        p = v["x"]
        left = sorted(
            (j for j in jobs if self.xy[jobs[j]["d"]] < p),
            key=lambda j: (-self.xy[jobs[j]["d"]], j),
        )
        right = sorted(
            (j for j in jobs if self.xy[jobs[j]["d"]] >= p),
            key=lambda j: (self.xy[jobs[j]["d"]], j),
        )
        alternatives = []
        for order in (left + right, right + left):
            seq = [(j, "d") for j in order]
            r = self.times(v, jobs, seq, True)
            if r is not None:
                alternatives.append((r[1], seq))
        if not alternatives:
            return None
        _, route = min(alternatives)
        for j in sorted(set(jobs) - v["aboard"], key=lambda k: (jobs[k]["requested"], k)):
            end = route.index((j, "d"))
            choices = []
            for k in range(end + 1):
                candidate = route[:k] + [(j, "p")] + route[k:]
                r = self.times(v, jobs, candidate, True)
                if r is not None:
                    choices.append((r[1], r[0], candidate))
            if not choices:
                return None
            route = min(choices)[2]
        # Feasible 2-opt refinements to improve routing distance, then the
        # passenger part of the source cost at equal distance.
        while True:
            r = self.times(v, jobs, route)
            assert r is not None
            best = (r[1], r[0], route)
            for i in range(len(route) - 1):
                for k in range(i + 2, len(route) + 1):
                    candidate = route[:i] + route[i:k][::-1] + route[k:]
                    rr = self.times(v, jobs, candidate)
                    if rr is not None and (rr[1], rr[0]) < best[:2]:
                        best = (rr[1], rr[0], candidate)
            if best[2] == route:
                break
            route = best[2]
        return route, self.times(v, jobs, route)

    def ride(self, o, d, j, ready=None):
        parked_representatives(self.d, self.fleet)
        chosen = None
        by_vehicle = {}
        requested = self.t if ready is None else ready
        for vid, v in self.fleet.items():
            if self.road(v["x"], self.xy[o]) > self.radius:
                continue
            jobs = {**v["jobs"], j: {"o": o, "d": d, "requested": requested, "ready": requested}}
            old = self.times(v, v["jobs"], v["route"])
            assert old is not None
            if v["relocating"] is not None:
                prev = self.road(v["x"], v["relocating"])
                old = (self.gamma * prev + (1 - self.gamma) * self.beta * prev**2, prev, {}, {})
            new = self.route(v, jobs)
            if new is None:
                continue
            seq, (value, T, picks, drops) = new
            diff = value - old[0]
            key = (self.sign * diff, drops[j], vid)
            candidate = dict(
                rank=key,
                veh=vid,
                o=o,
                d=d,
                route=seq,
                delta=diff,
                cost=value,
                prior_cost=old[0],
                eta=drops[j] - self.t,
                wait=picks[j] - self.t,
                ready=requested,
            )
            by_vehicle[vid] = candidate
            if chosen is None or key < chosen["rank"]:
                chosen = candidate
        if chosen:
            return {**chosen, "by_vehicle": by_vehicle}
        return chosen

    def vehicles(self):
        return {
            vid: {
                "x": v["x"],
                "aboard": sorted(v["aboard"]),
                "route": list(v["route"]),
                "relocating": v["relocating"],
                "jobs": {
                    j: {k: job[k] for k in ("o", "d", "requested", "ready")}
                    for j, job in v["jobs"].items()
                },
            }
            for vid, v in self.fleet.items()
        }

    def dispatch(self, evt, return_leg=False):
        j = evt["id"]
        o, d = evt["origin"], evt["destination"]
        root = evt["root"]
        cache = {}

        def get(a, b, ready=None):
            key = (a, b, ready)
            if key not in cache:
                cache[key] = self.ride(a, b, j, ready)
            return cache[key]

        direct = get(o, d)
        choices = []
        if direct:
            choices.append(
                dict(
                    mode="r",
                    score=self.sign * direct["delta"],
                    elapsed=direct["eta"],
                    a=None,
                    b=None,
                    pre=direct,
                    post=None,
                )
            )
        if not return_leg:
            stations = self.d["graph"]["stations"]
            k = self.d["dispatch"]["station_k"]
            entries = sorted(stations, key=lambda s: (self.trip(o, s), s))[:k]
            exits = sorted(stations, key=lambda s: (self.trip(s, d), s))[:k]
            for a, b in itertools.product(entries, exits):
                if (a, b) not in self.trains:
                    continue
                pre, post = get(o, a), get(b, d)
                for mode in ("rtw", "wtr", "rtr"):
                    p = pre if mode != "wtr" else None
                    q = post if mode != "rtw" else None
                    if mode != "wtr" and not p or mode != "rtw" and not q:
                        continue
                    wi = self.walk * self.trip(o, a) if not p else 0
                    wo = self.walk * self.trip(b, d) if not q else 0
                    enter = self.t + (p["eta"] if p else wi)
                    departure, arrive, base = self.train(a, b, enter)
                    if mode == "wtr":
                        q = get(b, d, arrive)
                        if not q:
                            continue
                    elapsed = (
                        q["eta"] if mode == "wtr" else arrive + (q["eta"] if q else wo) - self.t
                    )
                    score = (
                        base
                        + wi
                        + wo
                        + self.sign * ((p["delta"] if p else 0) + (q["delta"] if q else 0))
                    )
                    choices.append(
                        dict(mode=mode, score=score, elapsed=elapsed, a=a, b=b, pre=p, post=q)
                    )
        if not choices:
            self.halt = {
                "event": j,
                "time": self.t,
                "reason": "No vehicle inside specified practical search radius for any available service mode.",
            }
            return
        # The station pair with the shortest projected duration is found for
        # each transit mode. Compare those options by the selected P1 delta.
        menu = []
        for mode in ("r", "rtw", "wtr", "rtr"):
            group = [v for v in choices if v["mode"] == mode]
            if group:
                menu.append(
                    min(group, key=lambda v: (v["elapsed"], v["score"], v["a"] or "", v["b"] or ""))
                )
        c = min(menu, key=lambda v: (v["score"], v["elapsed"], v["mode"]))
        p = c["pre"] or c["post"]
        self.log.append(
            dict(
                time=self.t,
                request=j,
                root=root,
                origin=o,
                destination=d,
                mode=c["mode"],
                entry=c["a"],
                exit=c["b"],
                assigned=p["veh"],
                score=c["score"],
                before={"vehicles": self.vehicles()},
                actual_inserted_route=list(p["route"]),
                selected_ride_origin=p["o"],
                selected_ride_destination=p["d"],
                alternatives=[
                    {k: x[k] for k in ("mode", "score", "elapsed", "a", "b", "pre", "post")}
                    for x in choices
                ],
                viable_options=len(choices),
                menu=[
                    dict(mode=x["mode"], score=x["score"], elapsed=x["elapsed"], a=x["a"], b=x["b"])
                    for x in menu
                ],
            )
        )
        self.od[j] = (o, d)
        self.bybin[math.floor(self.t / self.delta)][self.nodes[o]["zone"]]["at"].append(self.xy[o])
        ctx = dict(mode=c["mode"], a=c["a"], b=c["b"], root=root, final=d)
        v = self.fleet[p["veh"]]
        if v["relocating"] is not None:
            self.moves.append(dict(t=self.t, switched=v["id"], x=v["x"]))
            v["relocating"] = None
        v["jobs"][j] = {
            "o": p["o"],
            "d": p["d"],
            "requested": p["ready"],
            "ready": p["ready"],
            "context": ctx,
        }
        v["route"] = list(p["route"])
        self.alloc[j] = v["id"]
        if c["mode"] == "wtr":
            readiness = self.t + self.walk * self.trip(o, c["a"])
            self.enter_train(ctx, readiness)

    def enter_train(self, ctx, readiness):
        depart, arrival, _ = self.train(ctx["a"], ctx["b"], readiness)
        root = ctx["root"]
        self.rail.append(
            dict(
                root=root,
                mode=ctx["mode"],
                entry=ctx["a"],
                exit=ctx["b"],
                readiness=readiness,
                depart=depart,
                arrival=arrival,
                final=ctx["final"],
            )
        )
        if ctx["mode"] == "rtw":
            self.push(
                arrival + self.walk * self.trip(ctx["b"], ctx["final"]),
                "walk_finish",
                {"root": root},
            )
        elif ctx["mode"] == "rtr":
            data = dict(id=root + "/exit", origin=ctx["b"], destination=ctx["final"], root=root)
            self.push(arrival, "exit", data)
            self.project[root] = (arrival, self.nodes[ctx["b"]]["zone"])

    def stop_time(self, v):
        if v["route"]:
            j, act = v["route"][0]
            job = v["jobs"][j]
            y = self.xy[job["o"] if act == "p" else job["d"]]
        elif v["relocating"] is not None:
            y = v["relocating"]
        else:
            return self.nowhere, None
        arrive = self.t + self.road(v["x"], y)
        if v["route"] and act == "p":
            arrive = max(arrive, job["ready"])
        return arrive, y

    def advance(self, t):
        before = self.t
        for v in self.fleet.values():
            end, y = self.stop_time(v)
            if y is None:
                continue
            if self.road(v["x"], y) <= t - before:
                v["x"] = y
            else:
                v["x"] += (t - before) / self.dir[int(y < v["x"])] * (1 if y >= v["x"] else -1)
        self.t = t
        for v in self.fleet.values():
            while True:
                end, y = self.stop_time(v)
                if end != t:
                    break
                if not v["route"]:
                    self.moves.append(dict(t=t, arrived=v["id"], x=v["x"]))
                    v["relocating"] = None
                    break
                j, action = v["route"].pop(0)
                job = v["jobs"][j]
                self.operations.append(
                    dict(
                        t=t,
                        vehicle=v["id"],
                        job=j,
                        action=action,
                        x=v["x"],
                        origin=job["o"],
                        destination=job["d"],
                        requested=job["requested"],
                    )
                )
                if action == "p":
                    assert len(v["aboard"]) < self.cap and j not in v["aboard"]
                    v["aboard"].add(j)
                    job["picked"] = t
                else:
                    assert j in v["aboard"]
                    v["aboard"].remove(j)
                    v["jobs"].pop(j)
                    duration = t - job["picked"]
                    zone = self.nodes[job["o"]]["zone"]
                    self.bybin[math.floor(t / self.delta)][zone]["served"].append(duration)
                    ctx = job["context"]
                    if ctx["mode"] in ("r", "wtr"):
                        self.finished[ctx["root"]] = t
                    else:
                        self.enter_train(ctx, t)

    def relocate(self):
        period = math.floor(self.t / self.delta)
        lag = list(range(period - 3, period))
        stats = [self.bybin[b] for b in lag]
        rates = []
        service = []
        centers = []
        projected = dict(self.project)
        for v in self.fleet.values():
            if not v["jobs"]:
                continue
            _, _, _, eta = self.times(v, v["jobs"], v["route"])
            for j, job in v["jobs"].items():
                ctx = job["context"]
                if ctx["mode"] == "rtr":
                    _, after, _ = self.train(ctx["a"], ctx["b"], eta[j])
                    projected[ctx["root"]] = (after, self.nodes[ctx["b"]]["zone"])
        for z in (0, 1):
            windows = [q[z] for q in stats]
            if any(not w["at"] or not w["served"] or not sum(w["served"]) for w in windows):
                self.halt = dict(
                    time=self.t,
                    epoch=self.h,
                    reason="Original three-bin estimator has a zero denominator",
                    periods=lag,
                    counts=[
                        [(len(r["at"]), len(r["served"]), sum(r["served"])) for r in q]
                        for q in stats
                    ],
                )
                return
            rates.append(sum(F(len(w["at"]), self.delta) for w in windows) / 3)
            rates[-1] += (
                sum(
                    1
                    for t, zone in projected.values()
                    if zone == z and self.t <= t < (period + 1) * self.delta
                )
                / self.delta
            )
            service.append(sum(F(len(w["served"]), sum(w["served"])) for w in windows) / 3)
            centers.append(sum(sum(w["at"]) / len(w["at"]) for w in windows) / 3)
        idle = [
            [
                v["id"]
                for v in self.fleet.values()
                if not v["route"] and v["relocating"] is None and self.zone(v["x"]) == z
            ]
            for z in (0, 1)
        ]
        rel = self.d["relocation"]
        zr = list(map(F, rel["zone_time_per_unit_right_left"]))
        times = [[abs(a - b) * zr[int(b < a)] for b in centers] for a in centers]
        counts = [len(ids) + extra for ids, extra in zip(idle, reserved_units(self.d))]
        if "parked_fleet" in self.d:
            result = fleet_optimum(
                counts,
                rel["limits"],
                times,
                rel["flow_cost"],
                rel["theta"],
                rates,
                service,
                self.d["queue"]["eta"],
                self.d["queue"]["b"],
                self.wmin,
            )
        else:
            result = best_relocation(
                rates,
                service,
                list(map(len, idle)),
                rel["limits"],
                times,
                rel["flow_cost"],
                rel["theta"],
                self.d["queue"]["eta"],
                self.d["queue"]["b"],
                self.wmin,
            )
        self.queue.append(
            dict(
                time=self.t,
                epoch=self.h,
                rates=rates,
                service=service,
                centroids=centers,
                idle=counts,
                recent_three=stats,
                anticipated_exits=projected,
                zone_times=times,
                result=result,
            )
        )
        self.h += 1
        if result["status"] != "proven_optimal":
            self.halt = dict(
                time=self.t,
                reason="P2 is infeasible at this epoch under the chosen printed W domain",
                epoch=self.h - 1,
            )
            return
        for z, vids in enumerate(idle):
            cross = result["optimum"]["W"][z][1 - z]
            if cross > len(vids):
                raise ValueError("Missing explicit moving vehicle")
            for vid in sorted(vids)[:cross]:
                self.moves.append(
                    dict(
                        t=self.t, departing=vid, origin=self.fleet[vid]["x"], target=centers[1 - z]
                    )
                )
                self.fleet[vid]["relocating"] = centers[1 - z]

    def run(self):
        while not self.halt:
            request = self.heap[0][0] if self.heap else self.nowhere
            physical = min(self.stop_time(v)[0] for v in self.fleet.values())
            if min(request, physical) == self.nowhere:
                break
            self.advance(min(request, physical))
            if self.heap and self.heap[0][0] == self.t:
                _, _, kind, data = heapq.heappop(self.heap)
                if kind == "walk_finish":
                    self.finished[data["root"]] = self.t
                    continue
                if kind == "exit":
                    self.project.pop(data["root"], None)
                self.dispatch(data, return_leg=kind == "exit")
                if not self.halt and self.t > max(
                    self.h * self.delta, F(self.d["policy"]["warmup"])
                ):
                    self.relocate()
        return dict(
            sign=self.sign,
            W_min=self.wmin,
            dispatches=self.log,
            relocations=self.queue,
            relocation_movements=self.moves,
            riding_events=self.operations,
            train_segments=self.rail,
            finished=self.finished,
            served_original=len(self.finished),
            scheduled_original=len(self.d["demand"]["events"]),
            halt=self.halt,
            maximum_completion_time=max(self.finished.values(), default=None),
            final_event_time=self.t,
        )


def supply_roots(d):
    if "parked_fleet" in d:
        reserved_units(d)
        return d
    q = d["queue"]
    q["rho_root_enclosures"] = [
        [
            list(map(str, ensure_positive_root(m, q["b"], Fraction(q["eta"]))))
            for m in range(1, cap + 1)
        ]
        for cap in d["relocation"]["limits"]
    ]
    return d


def encode_trace(trace):
    data = json.dumps(trace, separators=(",", ":"), allow_nan=False).encode()
    return base64.b64encode(zlib.compress(data, 9)).decode("ascii")


def solve(raw):
    data = supply_roots(json.loads(raw))
    traces, values = {}, {}
    for sign in (1, -1):
        for floor in (0, 1):
            key = f"sign{sign}_w{floor}"
            trace = json.loads(json.dumps(World(data, sign, floor).run(), default=str))
            if trace["halt"] is not None or trace["served_original"] != trace["scheduled_original"]:
                raise ValueError("Incomplete service")
            traces[key] = encode_trace(trace)
            values[key] = [str(r["result"]["objective"]) for r in trace["relocations"]]
    return dict(
        instance_sha256=sha256(raw).hexdigest(), trajectories=traces, objective_value=values
    )


if __name__ == "__main__":
    result = solve(Path(sys.argv[1]).read_bytes())
    Path(sys.argv[2]).write_text(json.dumps(result), encoding="utf8")
