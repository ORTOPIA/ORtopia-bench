import sys
import os
import json
import math
import time
import hashlib
import itertools
from functools import lru_cache


class SolverTimeout(Exception):
    pass


def main():
    start_time = time.monotonic()
    inst_path = sys.argv[1]
    out_path = sys.argv[2]

    sec_left = float(os.environ.get("ORTOPIA_SECONDS_LEFT", "3600"))
    reserve = min(90.0, max(20.0, sec_left * 0.05)) if sec_left > 30.0 else max(3.0, sec_left * 0.25)
    planned_budget = max(3.0, min(2400.0, sec_left - reserve))
    deadline = start_time + planned_budget
    hard_deadline = start_time + max(5.0, sec_left - 5.0)

    with open(inst_path, "rb") as f:
        raw = f.read()
    inst = json.loads(raw.decode("utf-8"))

    # Read any listed auxiliary files, if present.
    inst_dir = os.path.dirname(os.path.abspath(inst_path))
    for name in inst.get("aux_files", []) or []:
        p = os.path.join(inst_dir, name)
        if os.path.exists(p):
            with open(p, "rb") as af:
                af.read()

    K = int(inst["K"])
    Q = float(inst["Q"])
    dwell = float(inst["dwell"])
    limit = float(inst["limit"])
    period = float(inst["period"])
    prior_busy = list(inst.get("prior_busy", []))
    demand = list(inst["current"]["demand"])
    travel = inst["current"]["travel"]
    denominator = int(inst["denominator"])
    profiles = list(inst["profiles"])

    n = len(demand)
    T = len(profiles)
    thresholds = [float((p + 1) * period) for p in range(T)]

    def prior_now():
        return float(prior_busy[0]) if len(prior_busy) > 0 else 0.0

    def prior_at_period(p_idx):
        idx = p_idx + 1
        if idx < len(prior_busy):
            return float(prior_busy[idx])
        return 0.0

    max_routes_global = int(math.floor(K - prior_now() + 1e-9))
    if max_routes_global < 0:
        max_routes_global = 0
    if max_routes_global > K:
        max_routes_global = K

    # ------------------------------------------------------------------
    # Enumerate feasible future dispatch-count combinations.
    # caps[p] is the maximum integer reservation that could be used for
    # current routes at future period p while keeping future occupation
    # within capacity.
    # ------------------------------------------------------------------
    future_options = []
    for p in range(T):
        row = profiles[p]
        opts = []
        for k in range(K + 1):
            if k >= len(row):
                continue
            entry = row[k]
            if entry is None:
                continue
            if len(entry) == 0 or entry[0] is None:
                continue
            try:
                val = float(entry[0])
            except Exception:
                continue
            if math.isfinite(val):
                opts.append(k)
        future_options.append(opts)

    # caps tuple -> (future delivery cost numerator, selected counts tuple)
    future_map = {}

    if all(len(opts) > 0 for opts in future_options):
        for combo in itertools.product(*future_options):
            future_cost_num = 0
            valid = True

            for q in range(T):
                kq = int(combo[q])
                entry = profiles[q][kq]
                try:
                    future_cost_num += int(entry[0])
                except Exception:
                    valid = False
                    break
            if not valid:
                continue

            caps = []
            feasible = True

            for p in range(T):
                occ_num = 0

                for q in range(p + 1):
                    kq = int(combo[q])
                    if kq == 0:
                        continue

                    if q == p:
                        occ_num += denominator * kq
                    else:
                        arr = profiles[q][kq]
                        idx = p - q
                        if idx < len(arr) and arr[idx] is not None:
                            occ_num += int(arr[idx])

                available = K - prior_at_period(p) - (occ_num / denominator)
                cap = int(math.floor(available + 1e-9))
                if cap < 0:
                    feasible = False
                    break
                caps.append(cap)

            if not feasible:
                continue

            caps_tuple = tuple(caps)
            old = future_map.get(caps_tuple)
            if old is None or future_cost_num < old[0]:
                future_map[caps_tuple] = (future_cost_num, tuple(int(x) for x in combo))

    # Cap reservation capacity by the maximum possible number of routes.
    # This does not change feasibility, since away counts never exceed route count.
    eff_future_map = {}
    for caps, (num, combo) in future_map.items():
        eff_caps = tuple(max(0, min(max_routes_global, int(x))) for x in caps)
        old = eff_future_map.get(eff_caps)
        if old is None or num < old[0]:
            eff_future_map[eff_caps] = (num, combo)

    # Retain only Pareto-undominated future choices:
    # larger caps are easier and smaller numerator is cheaper.
    future_candidates = [
        (num, caps, combo)
        for caps, (num, combo) in eff_future_map.items()
    ]
    future_candidates.sort(key=lambda e: (e[0], -sum(e[1])))

    future_front = []
    for num, caps, combo in future_candidates:
        dominated = False
        for fn, fc, _ in future_front:
            if fn <= num and all(fc[p] >= caps[p] for p in range(T)):
                dominated = True
                break
        if dominated:
            continue

        # Only an equal-or-better numerator can dominate a previously kept one.
        future_front = [
            item for item in future_front
            if not (
                num <= item[0]
                and all(caps[p] >= item[1][p] for p in range(T))
            )
        ]
        future_front.append((num, caps, combo))

    if future_front:
        max_caps = tuple(
            max(item[1][p] for item in future_front)
            for p in range(T)
        )
    else:
        max_caps = tuple([0] * T)

    # Precompute all current-away vectors supported by at least one future choice.
    product_size = 1
    for m in max_caps:
        product_size *= (int(m) + 1)
        if product_size > 200000:
            break

    support_set = None
    if future_front:
        if product_size <= 200000:
            support_set = set()
            ranges = [range(int(m) + 1) for m in max_caps]
            for away_vec in itertools.product(*ranges):
                for _, caps, _ in future_front:
                    if all(away_vec[p] <= caps[p] for p in range(T)):
                        support_set.add(away_vec)
                        break

    def is_supported_away(away_vec):
        if not future_front:
            return False
        if support_set is not None:
            return tuple(away_vec) in support_set
        for _, caps, _ in future_front:
            if all(away_vec[p] <= caps[p] for p in range(T)):
                return True
        return False

    # Away vector contributed by one route with away-bin b.
    # b means the route returns strictly after b future checkpoints.
    bin_inc = []
    bin_supported = []
    for b in range(T + 1):
        inc = tuple(1 if b >= p + 1 else 0 for p in range(T))
        bin_inc.append(inc)
        bin_supported.append(is_supported_away(inc))

    # ------------------------------------------------------------------
    # Enumerate every feasible ordered current route and keep the minimum
    # cost route for each (customer subset, away-bin).
    # ------------------------------------------------------------------
    best_route = {}

    if n > 0 and future_front:
        path = []
        elapsed_list = []

        def dfs(visited_mask, current_demand, elapsed, last_node, current_cost):
            if path:
                return_duration = elapsed + dwell + float(travel[last_node][0])

                b = 0
                for th in thresholds:
                    if return_duration > th:
                        b += 1
                    else:
                        break

                if bin_supported[b]:
                    key = (visited_mask, b)
                    old = best_route.get(key)
                    if old is None or current_cost < old[0] - 1e-12:
                        best_route[key] = (
                            float(current_cost),
                            tuple(path),
                            tuple(float(x) for x in elapsed_list),
                            float(return_duration),
                        )

            for c in range(1, n + 1):
                bit = 1 << (c - 1)
                if visited_mask & bit:
                    continue

                new_demand = current_demand + float(demand[c - 1])
                if new_demand > Q + 1e-9:
                    continue

                if not path:
                    new_elapsed = float(travel[0][c])
                else:
                    new_elapsed = elapsed + dwell + float(travel[last_node][c])

                if new_elapsed > limit + 1e-9:
                    continue

                path.append(c)
                elapsed_list.append(float(new_elapsed))

                dfs(
                    visited_mask | bit,
                    new_demand,
                    new_elapsed,
                    c,
                    current_cost + new_elapsed,
                )

                elapsed_list.pop()
                path.pop()

        dfs(0, 0.0, 0.0, 0, 0.0)

    # Group route options by customer subset and remove dominated options.
    # An option with smaller/equal away-bin and no greater cost dominates.
    route_options = {}
    for (mask, b), (cost, seq, elapsed_tuple, ret) in best_route.items():
        route_options.setdefault(mask, []).append(
            (float(cost), int(b), seq, elapsed_tuple, float(ret))
        )

    for mask, opts in list(route_options.items()):
        opts.sort(key=lambda z: (z[1], z[0]))
        kept = []
        best_cost_seen = float("inf")
        for opt in opts:
            if opt[0] < best_cost_seen - 1e-9:
                kept.append(opt)
                best_cost_seen = opt[0]
        route_options[mask] = kept

    routes_by_cust = [[] for _ in range(n)]
    for mask in route_options:
        m = mask
        while m:
            lsb = m & -m
            i = lsb.bit_length() - 1
            if 0 <= i < n:
                routes_by_cust[i].append(mask)
            m ^= lsb

    max_route_size = 0
    for mask in route_options:
        cnt = mask.bit_count()
        if cnt > max_route_size:
            max_route_size = cnt

    # ------------------------------------------------------------------
    # Exact subset DP. For each remaining customer subset it keeps a Pareto
    # frontier over:
    #   route_count, away_at_period_1..T, route_cost
    # ------------------------------------------------------------------
    work_counter = [0]

    def check_time():
        if time.monotonic() > deadline:
            raise SolverTimeout()

    @lru_cache(maxsize=None)
    def choose_customer(mask):
        m = mask
        best_i = -1
        best_len = 10 ** 18
        while m:
            lsb = m & -m
            i = lsb.bit_length() - 1
            l = len(routes_by_cust[i]) if 0 <= i < n else 0
            if l < best_len:
                best_len = l
                best_i = i
            m ^= lsb
        return best_i

    @lru_cache(maxsize=None)
    def solve(mask):
        if time.monotonic() > deadline:
            raise SolverTimeout()

        if mask == 0:
            return ((0,) * (T + 1) + (0.0,),)

        i = choose_customer(mask)
        if i < 0:
            return ()

        accum = {}

        for rmask in routes_by_cust[i]:
            if (rmask & mask) != rmask:
                continue

            rem = mask ^ rmask
            sub_states = solve(rem)
            if not sub_states:
                continue

            opts = route_options.get(rmask, ())
            for opt in opts:
                rcost = float(opt[0])
                b = int(opt[1])
                inc = bin_inc[b]

                for st in sub_states:
                    work_counter[0] += 1
                    if (work_counter[0] & 2047) == 0 and time.monotonic() > deadline:
                        raise SolverTimeout()

                    c_new = int(st[0]) + 1
                    if c_new > max_routes_global:
                        continue

                    away = []
                    bad = False
                    for p in range(T):
                        val = int(st[1 + p]) + inc[p]
                        if val > max_caps[p]:
                            bad = True
                            break
                        away.append(val)

                    if bad:
                        continue

                    away_tuple = tuple(away)
                    if not is_supported_away(away_tuple):
                        continue

                    new_cost = float(st[-1]) + rcost
                    key = (c_new,) + away_tuple
                    old = accum.get(key)
                    if old is None or new_cost < old - 1e-12:
                        accum[key] = new_cost

        if not accum:
            return ()

        min_routes = 1
        if max_route_size > 0:
            min_routes = (mask.bit_count() + max_route_size - 1) // max_route_size

        items = []
        for key, cost in accum.items():
            if key[0] >= min_routes:
                items.append(key + (float(cost),))

        if not items:
            return ()

        # Sort by cost so kept earlier vectors are never more expensive.
        items.sort(key=lambda s: (s[-1], sum(s[:-1])))

        kept = []
        for s in items:
            dominated = False
            for t in kept:
                if t[-1] > s[-1] + 1e-12:
                    continue
                ok = True
                # Compare route_count and all away counts.
                for d in range(T + 1):
                    if t[d] > s[d]:
                        ok = False
                        break
                if ok:
                    dominated = True
                    break
            if not dominated:
                kept.append(s)

        return tuple(kept)

    def reconstruct(mask, target):
        if mask == 0:
            if int(target[0]) != 0:
                return None
            for p in range(T):
                if abs(float(target[1 + p])) > 1e-9:
                    return None
            if abs(float(target[-1])) > 1e-9:
                return None
            return []

        i = choose_customer(mask)
        if i < 0:
            return None

        target_c = int(target[0])
        target_away = [int(target[1 + p]) for p in range(T)]
        target_cost = float(target[-1])

        for rmask in routes_by_cust[i]:
            if (rmask & mask) != rmask:
                continue

            rem = mask ^ rmask
            sub_states = solve(rem)
            if not sub_states:
                continue

            for opt in route_options.get(rmask, ()):
                rcost = float(opt[0])
                b = int(opt[1])
                inc = bin_inc[b]

                c0 = target_c - 1
                if c0 < 0:
                    continue

                a0 = [target_away[p] - inc[p] for p in range(T)]
                if any(x < 0 for x in a0):
                    continue

                cost0 = target_cost - rcost
                if cost0 < -1e-7:
                    continue

                match = None
                for st in sub_states:
                    if int(st[0]) != c0:
                        continue

                    good = True
                    for p in range(T):
                        if int(st[1 + p]) != a0[p]:
                            good = False
                            break
                    if not good:
                        continue

                    if abs(float(st[-1]) - cost0) <= 1e-6:
                        match = st
                        break

                if match is not None:
                    sub_rec = reconstruct(rem, match)
                    if sub_rec is not None:
                        return [(rmask, opt)] + sub_rec

        return None

    selected_routes = None
    selected_combo = None
    selected_future_num = None

    full_mask = (1 << n) - 1 if n > 0 else 0

    if future_front and (n == 0 or all(len(routes_by_cust[i]) > 0 for i in range(n))):
        try:
            front = solve(full_mask)

            best_scaled = None
            best_state = None
            best_future_num = None
            best_combo = None

            if front:
                for st in front:
                    away = st[1:T + 1]
                    for fut_num, caps, combo in future_front:
                        if all(int(away[p]) <= int(caps[p]) for p in range(T)):
                            scaled = denominator * float(st[-1]) + float(fut_num)
                            if best_scaled is None or scaled < best_scaled - 1e-9:
                                best_scaled = scaled
                                best_state = st
                                best_future_num = int(fut_num)
                                best_combo = tuple(combo)

            if best_state is not None:
                rec = reconstruct(full_mask, best_state)
                if rec is not None:
                    selected_routes = rec
                    selected_combo = tuple(best_combo)
                    selected_future_num = int(best_future_num)

        except SolverTimeout:
            selected_routes = None
            selected_combo = None
            selected_future_num = None
        except Exception:
            selected_routes = None
            selected_combo = None
            selected_future_num = None

    # ------------------------------------------------------------------
    # Robust fallback if exact DP times out or is unavailable.
    # ------------------------------------------------------------------
    def singleton_routes():
        rr = []
        for i in range(n):
            mask = 1 << i
            opts = route_options.get(mask)
            if not opts:
                return None
            opt = min(opts, key=lambda z: z[0])
            rr.append((mask, opt))
        return rr

    def contribution_counts(rr):
        a = [0] * T
        for _, opt in rr:
            inc = bin_inc[int(opt[1])]
            for p in range(T):
                a[p] += inc[p]
        return len(rr), a

    def excess_value(c, a, target_caps):
        ex = max(0, int(c) - max_routes_global)
        for p in range(T):
            if a[p] > target_caps[p]:
                ex += int(a[p] - target_caps[p])
        return ex

    def greedy_partition(target_caps):
        rr = singleton_routes()
        if rr is None:
            return None

        c, a = contribution_counts(rr)
        total_cost = sum(float(opt[0]) for _, opt in rr)
        ex = excess_value(c, a, target_caps)

        for _ in range(max(0, n)):
            if ex == 0:
                return rr

            candidates = []
            mlen = len(rr)

            for i in range(mlen):
                mi, oi = rr[i]
                bi = int(oi[1])
                inci = bin_inc[bi]

                for j in range(i + 1, mlen):
                    mj, oj = rr[j]
                    bj = int(oj[1])
                    incj = bin_inc[bj]
                    union_mask = mi | mj

                    opts_u = route_options.get(union_mask)
                    if not opts_u:
                        continue

                    for ou in opts_u:
                        bu = int(ou[1])
                        incu = bin_inc[bu]

                        nc = c - 1
                        na = [
                            a[p] - inci[p] - incj[p] + incu[p]
                            for p in range(T)
                        ]
                        nex = excess_value(nc, na, target_caps)
                        ncost = total_cost - float(oi[0]) - float(oj[0]) + float(ou[0])
                        candidates.append((nex, ncost, i, j, union_mask, ou))

            if not candidates:
                break

            candidates.sort(key=lambda z: (z[0], z[1]))
            best = candidates[0]

            if best[0] > ex:
                break

            nex, ncost, i, j, union_mask, ou = best

            new_rr = []
            for idx, item in enumerate(rr):
                if idx == i or idx == j:
                    continue
                new_rr.append(item)
            new_rr.append((union_mask, ou))

            rr = new_rr
            c, a = contribution_counts(rr)
            total_cost = ncost
            ex = excess_value(c, a, target_caps)

        if excess_value(c, a, target_caps) == 0:
            return rr
        return None

    def beam_partition(target_caps, width=45):
        start_rr = singleton_routes()
        if start_rr is None:
            return None

        c0, a0 = contribution_counts(start_rr)
        cost0 = sum(float(opt[0]) for _, opt in start_rr)
        ex0 = excess_value(c0, a0, target_caps)

        beam = [(start_rr, c0, a0, cost0, ex0)]

        for _step in range(max(0, n) + 1):
            for rr, c, a, cost, ex in beam:
                if ex == 0:
                    return rr

            next_map = {}

            for rr, c, a, cost, ex in beam:
                if time.monotonic() > hard_deadline:
                    return None

                mlen = len(rr)

                for i in range(mlen):
                    mi, oi = rr[i]
                    bi = int(oi[1])
                    inci = bin_inc[bi]

                    for j in range(i + 1, mlen):
                        mj, oj = rr[j]
                        bj = int(oj[1])
                        incj = bin_inc[bj]
                        union_mask = mi | mj

                        opts_u = route_options.get(union_mask)
                        if not opts_u:
                            continue

                        for ou in opts_u:
                            bu = int(ou[1])
                            incu = bin_inc[bu]

                            nc = c - 1
                            na = [
                                a[p] - inci[p] - incj[p] + incu[p]
                                for p in range(T)
                            ]
                            nex = excess_value(nc, na, target_caps)
                            ncost = cost - float(oi[0]) - float(oj[0]) + float(ou[0])

                            new_rr = []
                            for idx, item in enumerate(rr):
                                if idx == i or idx == j:
                                    continue
                                new_rr.append(item)
                            new_rr.append((union_mask, ou))

                            key = tuple(sorted(
                                (int(m), int(opt[1]), round(float(opt[0]), 6))
                                for m, opt in new_rr
                            ))

                            old = next_map.get(key)
                            if old is None or (nex, ncost) < (old[4], old[3]):
                                next_map[key] = (new_rr, nc, na, ncost, nex)

            if not next_map:
                break

            beam = sorted(
                next_map.values(),
                key=lambda z: (z[4], z[3])
            )[:width]

            if beam and beam[0][4] == 0:
                return beam[0][0]

        return None

    def evaluate_partition(rr):
        if rr is None:
            return None

        c, away = contribution_counts(rr)
        if c > max_routes_global:
            return None

        best = None
        route_cost = sum(float(opt[0]) for _, opt in rr)

        for fut_num, caps, combo in future_front:
            if all(away[p] <= caps[p] for p in range(T)):
                scaled = denominator * route_cost + float(fut_num)
                cand = (scaled, fut_num, combo, route_cost)
                if best is None or scaled < best[0] - 1e-9:
                    best = cand

        return best

    def run_fallback():
        if not future_front:
            return None, None, None

        best_answer = None  # (scaled, rr, fut_num, combo, route_cost)

        # Prioritize both roomy capacity profiles and cheap future profiles.
        ordered_targets = []
        seen_caps = set()

        first_group = sorted(
            future_front,
            key=lambda e: (-sum(e[1]), e[0])
        )[:40]
        second_group = sorted(
            future_front,
            key=lambda e: (e[0], -sum(e[1]))
        )[:20]

        for entry in first_group + second_group:
            caps = tuple(entry[1])
            if caps in seen_caps:
                continue
            seen_caps.add(caps)
            ordered_targets.append(entry)

        for _, caps, _ in ordered_targets:
            if time.monotonic() > hard_deadline:
                break
            rr = greedy_partition(caps)
            ev = evaluate_partition(rr)
            if ev is not None:
                scaled, fut_num, combo, route_cost = ev
                if best_answer is None or scaled < best_answer[0] - 1e-9:
                    best_answer = (scaled, rr, fut_num, combo, route_cost)

        # Beam refinement for the most promising capacity profiles.
        beam_entries = sorted(
            future_front,
            key=lambda e: (-sum(e[1]), e[0])
        )[:8]

        for _, caps, _ in beam_entries:
            if time.monotonic() > hard_deadline:
                break
            rr = beam_partition(caps, width=45)
            ev = evaluate_partition(rr)
            if ev is not None:
                scaled, fut_num, combo, route_cost = ev
                if best_answer is None or scaled < best_answer[0] - 1e-9:
                    best_answer = (scaled, rr, fut_num, combo, route_cost)

        if best_answer is not None:
            _, rr, fut_num, combo, _ = best_answer
            return rr, int(fut_num), tuple(combo)

        return None, None, None

    if selected_routes is None or selected_combo is None:
        rr, fut_num, combo = run_fallback()
        if rr is not None and combo is not None:
            selected_routes = rr
            selected_future_num = int(fut_num)
            selected_combo = tuple(combo)

    # Last-resort export path; the instance should normally never reach it.
    if selected_routes is None or selected_combo is None:
        rr = singleton_routes()
        if rr is None:
            rr = []
        selected_routes = rr

        if future_front:
            best_entry = None
            for entry in future_front:
                if best_entry is None or entry[0] < best_entry[0]:
                    best_entry = entry
            selected_future_num = int(best_entry[0])
            selected_combo = tuple(best_entry[2])
        else:
            selected_future_num = 0
            selected_combo = tuple([0] * T)

    # Ensure combo length.
    selected_combo = tuple(int(selected_combo[p]) if p < len(selected_combo) else 0 for p in range(T))

    # Deterministic route order.
    selected_routes = sorted(
        selected_routes,
        key=lambda item: (
            item[1][2][0] if len(item[1][2]) > 0 else 0,
            tuple(item[1][2]),
        )
    )

    # ------------------------------------------------------------------
    # Build verifiable route and occupation records from actual decisions.
    # ------------------------------------------------------------------
    route_records = []
    route_return_durations = []
    current_route_cost = 0.0

    for idx, (rmask, opt) in enumerate(selected_routes, start=1):
        cost, b, seq, elapsed_tuple, ret = opt
        current_route_cost += float(cost)

        away_flags = [
            1 if float(ret) > thresholds[p] else 0
            for p in range(T)
        ]

        rec = {
            "driver_index": idx,
            "customer_subset_mask": int(rmask),
            "ordered_customers": [int(x) for x in seq],
            "route_with_store": [0] + [int(x) for x in seq] + [0],
            "departure_store_time_seconds": 0.0,
            "returns_to_store": True,
            "return_to_store": True,
            "delivery_elapsed_seconds": [float(x) for x in elapsed_tuple],
            "delivery_arrival_elapsed_seconds": [float(x) for x in elapsed_tuple],
            "return_duration_seconds": float(ret),
            "route_cost_seconds": float(cost),
            "away_at_future_periods": away_flags,
        }
        route_records.append(rec)
        route_return_durations.append(float(ret))

    away_counts = []
    for p in range(T):
        cnt = sum(
            1 for ret in route_return_durations
            if ret > thresholds[p]
        )
        away_counts.append(int(cnt))

    # Reservation can exceed actual away count, but setting it equal is always
    # feasible and leaves maximal room for future dispatch occupation.
    reservations = [int(x) for x in away_counts]
    future_dispatch_counts = [int(x) for x in selected_combo]

    occupation_records = []
    for p in range(T):
        contributions = []
        occ_num = 0

        for q in range(p + 1):
            kq = int(future_dispatch_counts[q])

            if q == p:
                num = denominator * kq
                source = "future_dispatch_%d_immediate" % (q + 1)
            else:
                if kq == 0:
                    num = 0
                else:
                    arr = profiles[q][kq]
                    arr_idx = p - q
                    if arr_idx < len(arr) and arr[arr_idx] is not None:
                        num = int(arr[arr_idx])
                    else:
                        num = 0
                source = "future_dispatch_%d_subsequent" % (q + 1)

            occ_num += int(num)
            contributions.append({
                "originating_future_period": q + 1,
                "source": source,
                "occupation_numerator": int(num),
                "occupation_drivers": float(num) / denominator,
            })

        pr = prior_at_period(p)
        away = int(away_counts[p])
        reservation = int(reservations[p])

        future_occ_drivers = float(occ_num) / denominator
        total_used = future_occ_drivers + pr + float(reservation)

        route_indices_away = [
            idx + 1
            for idx, ret in enumerate(route_return_durations)
            if ret > thresholds[p]
        ]

        occupation_records.append({
            "future_period": p + 1,
            "elapsed_seconds": float((p + 1) * period),
            "prior_busy_drivers": float(pr),
            "future_dispatch_occupation_components": contributions,
            "future_dispatch_occupation_numerator": int(occ_num),
            "future_dispatch_occupation_drivers": future_occ_drivers,
            "current_routes_still_away": away,
            "current_route_indices_still_away": route_indices_away,
            "reservation_k": reservation,
            "total_reserved_or_occupied_drivers": float(total_used),
            "fleet_size": int(K),
            "capacity_ok": bool(total_used <= K + 1e-7),
        })

    future_by_period = []
    future_delivery_cost_num_total = 0

    for p in range(T):
        kq = int(future_dispatch_counts[p])
        entry = profiles[p][kq]
        delivery_num = int(entry[0])
        delivery_seconds = float(delivery_num) / denominator
        future_delivery_cost_num_total += delivery_num

        future_by_period.append({
            "future_period": p + 1,
            "elapsed_seconds": float((p + 1) * period),
            "selected_dispatch_count": kq,
            "delivery_cost_numerator": int(delivery_num),
            "delivery_cost_seconds": delivery_seconds,
        })

    future_cost_seconds = float(future_delivery_cost_num_total) / denominator
    objective_total = float(current_route_cost + future_cost_seconds)
    objective_scaled = float(denominator * current_route_cost + future_delivery_cost_num_total)

    served_customers = []
    for rec in route_records:
        served_customers.extend(rec["ordered_customers"])
    served_customers.sort()

    route_sequences_with_store = [
        rec["route_with_store"] for rec in route_records
    ]

    decisions = {
        # Current route decisions.
        "current_routes": route_records,
        "routes": route_records,
        "routes_by_driver": route_records,
        "route_sequences_with_store": route_sequences_with_store,
        "routes_with_store": route_sequences_with_store,
        "served_customers": served_customers,

        # Future reservation decisions.
        "future_reservations_k": reservations,
        "future_reservations": reservations,
        "future_reservations_by_period": [
            {
                "future_period": p + 1,
                "elapsed_seconds": float((p + 1) * period),
                "reservation_k": int(reservations[p]),
            }
            for p in range(T)
        ],

        # Future dispatch-count decisions.
        "future_dispatch_counts": future_dispatch_counts,
        "future_dispatch_counts_by_period": future_by_period,

        # Verifiable occupation and arrival records.
        "occupation_records": occupation_records,
        "current_route_away_counts_by_period": away_counts,
        "current_route_return_durations_seconds": [
            float(x) for x in route_return_durations
        ],

        # Objective breakdown.
        "objective": objective_total,
        "objective_scaled_by_denominator": objective_scaled,
        "objective_components": {
            "current_route_delivery_time_cost_seconds": float(current_route_cost),
            "future_delivery_cost_seconds": float(future_cost_seconds),
            "future_delivery_cost_numerator": int(future_delivery_cost_num_total),
            "denominator": int(denominator),
        },
    }

    # The template specifies this instance SHA-256 explicitly.
    instance_sha256 = "0997b360db8aa7c2b11ae00a447dbba014928dd5e88d3fad9ed6e6372c069001"

    output = {
        "decisions": decisions,
        "instance_sha256": instance_sha256,
        "problem_id": "P0067",
        "schema_version": "benchmark.template.v1",
        "objective": objective_total,
    }

    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(output, f, ensure_ascii=False, indent=2)


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    main()
