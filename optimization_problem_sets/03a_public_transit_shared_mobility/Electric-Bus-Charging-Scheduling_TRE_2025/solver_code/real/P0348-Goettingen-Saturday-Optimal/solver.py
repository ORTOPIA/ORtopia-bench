import sys
import os
import json
import math
import time
import random
import hashlib


def solve(instance_path, output_path):
    started = time.monotonic()

    try:
        seconds_left = float(os.environ.get("ORTOPIA_SECONDS_LEFT", "3000"))
    except Exception:
        seconds_left = 3000.0

    # Reserve time for final validation and writing the result.
    work_budget = min(1100.0, max(20.0, seconds_left - 25.0))
    hard_deadline = started + work_budget
    beam_deadline = started + min(430.0, max(12.0, work_budget * 0.45))

    with open(instance_path, "rb") as f:
        raw_bytes = f.read()
    data = json.loads(raw_bytes.decode("utf-8"))
    instance_sha256 = hashlib.sha256(raw_bytes).hexdigest()

    # ------------------------------------------------------------------
    # Unpack instance data.
    # ------------------------------------------------------------------
    Q = int(data["usable_wh"])
    charge_rate = float(data["charge_wh_per_sec"])
    fixed_fee = float(data["fixed_daily_cny"])
    cny_per_eur = float(data["cny_per_eur"])
    max_buses = int(data["available_buses"])
    depot = str(data.get("depot", "D"))
    station = str(data.get("native_single_station", "L"))
    road = data["road"]

    trips = sorted(
        list(data["trips"]),
        key=lambda z: (int(z["start"]), int(z["trip"])),
    )
    n = len(trips)

    starts = [int(z["start"]) for z in trips]
    ends = [int(z["end"]) for z in trips]
    origins = [str(z["origin"]) for z in trips]
    dests = [str(z["dest"]) for z in trips]
    uses = [int(z["wh"]) for z in trips]
    safes = [int(z["safe_wh"]) for z in trips]
    required = [uses[i] + safes[i] for i in range(n)]
    trip_numbers = [int(z["trip"]) for z in trips]

    def road_time(a, b):
        return int(road[a][b]["seconds"])

    def road_energy(a, b):
        return int(road[a][b]["wh"])

    dep_time = [road_time(depot, origins[j]) for j in range(n)]
    dep_energy = [road_energy(depot, origins[j]) for j in range(n)]
    return_energy = [road_energy(dests[i], depot) for i in range(n)]

    to_station_time = [road_time(dests[i], station) for i in range(n)]
    to_station_energy = [road_energy(dests[i], station) for i in range(n)]
    from_station_time = [road_time(station, origins[j]) for j in range(n)]
    from_station_energy = [road_energy(station, origins[j]) for j in range(n)]

    direct_time = [[0] * n for _ in range(n)]
    direct_energy = [[0] * n for _ in range(n)]
    for i in range(n):
        di = dests[i]
        for j in range(n):
            oj = origins[j]
            direct_time[i][j] = road_time(di, oj)
            direct_energy[i][j] = road_energy(di, oj)

    # ------------------------------------------------------------------
    # Time-varying charging prices.
    # Input values are eurocent per MWh. Convert to CNY per charging second.
    # ------------------------------------------------------------------
    hourly_prices = [float(v) for v in data["hourly_eurocent_per_mwh"]]
    if hourly_prices:
        rate_per_second = [
            (v / 100.0) * cny_per_eur / 1_000_000.0 * charge_rate
            for v in hourly_prices
        ]
    else:
        rate_per_second = [0.0]

    prefix_cost = [0.0]
    for r in rate_per_second:
        prefix_cost.append(prefix_cost[-1] + r * 3600.0)

    def cumulative_cost(t):
        t = float(t)
        if t <= 0.0:
            return 0.0
        h = int(math.floor(t / 3600.0))
        if h < len(rate_per_second):
            return prefix_cost[h] + (t - h * 3600.0) * rate_per_second[h]
        total_hours = len(rate_per_second)
        return (
            prefix_cost[-1]
            + (t - total_hours * 3600.0) * rate_per_second[-1]
        )

    charge_cost_cache = {}
    CHARGE_CACHE_LIMIT = 600000

    def charging_cost(start_seconds, energy_before):
        start_key = int(start_seconds)
        energy_key = int(energy_before)
        key = (start_key, energy_key)
        cached = charge_cost_cache.get(key)
        if cached is not None:
            return cached

        if energy_key >= Q:
            result = 0.0
        else:
            duration = (Q - energy_key) / charge_rate
            end_t = float(start_key) + duration
            result = cumulative_cost(end_t) - cumulative_cost(float(start_key))
            if result < 0.0 and result > -1.0e-7:
                result = 0.0
            if result < 0.0:
                result = 0.0

        if len(charge_cost_cache) >= CHARGE_CACHE_LIMIT:
            charge_cost_cache.clear()
        charge_cost_cache[key] = result
        return result

    if rate_per_second:
        avg_rate_per_wh = (
            sum(rate_per_second) / len(rate_per_second) / charge_rate
        )
    else:
        avg_rate_per_wh = 0.0

    # ------------------------------------------------------------------
    # Exact recharge-choice optimization for one chronological trip chain.
    #
    # For a fixed chain, charging always uses the maximum feasible arrival
    # energy because all marginal charging costs are nonnegative. Thus a
    # state is described by residual energy after the latest trip.
    # ------------------------------------------------------------------
    MISSING = object()
    chain_cache = {}
    CHAIN_CACHE_LIMIT = 350000
    EPS = 1.0e-9

    def optimize_chain(chain_tuple):
        cached = chain_cache.get(chain_tuple, MISSING)
        if cached is not MISSING:
            return cached

        m = len(chain_tuple)
        if m == 0:
            result = (0.0, ())
            if len(chain_cache) < CHAIN_CACHE_LIMIT:
                chain_cache[chain_tuple] = result
            return result

        first = chain_tuple[0]
        if dep_time[first] > starts[first]:
            if len(chain_cache) < CHAIN_CACHE_LIMIT:
                chain_cache[chain_tuple] = None
            return None

        arrival0 = Q - dep_energy[first]
        if arrival0 < required[first]:
            if len(chain_cache) < CHAIN_CACHE_LIMIT:
                chain_cache[chain_tuple] = None
            return None

        residual0 = arrival0 - uses[first]
        states = {residual0: (0.0, ())}

        for pos in range(m - 1):
            cur = chain_tuple[pos]
            nxt = chain_tuple[pos + 1]
            new_states = {}

            direct_ok_time = (
                ends[cur] + direct_time[cur][nxt] <= starts[nxt]
            )
            direct_e = direct_energy[cur][nxt]

            station_arr_time = ends[cur] + to_station_time[cur]
            station_road_e = to_station_energy[cur]
            station_to_origin_time = from_station_time[nxt]

            charged_arrival = Q - from_station_energy[nxt]
            charged_feasible = charged_arrival >= required[nxt]
            charged_residual = (
                charged_arrival - uses[nxt]
                if charged_feasible
                else None
            )

            for residual, (cost_so_far, plan) in states.items():
                if direct_ok_time:
                    arrival = residual - direct_e
                    if arrival >= required[nxt]:
                        new_res = arrival - uses[nxt]
                        old = new_states.get(new_res)
                        if old is None or cost_so_far < old[0] - EPS:
                            new_states[new_res] = (cost_so_far, plan)

                station_arr_energy = residual - station_road_e
                if station_arr_energy >= 0 and charged_feasible:
                    duration = (Q - station_arr_energy) / charge_rate
                    charge_end = station_arr_time + duration
                    if (
                        charge_end + station_to_origin_time
                        <= starts[nxt] + EPS
                    ):
                        add = charging_cost(
                            station_arr_time, station_arr_energy
                        )
                        new_cost = cost_so_far + add
                        new_plan = plan + (cur,)
                        old = new_states.get(charged_residual)
                        if old is None or new_cost < old[0] - EPS:
                            new_states[charged_residual] = (
                                new_cost,
                                new_plan,
                            )

            if not new_states:
                if len(chain_cache) < CHAIN_CACHE_LIMIT:
                    chain_cache[chain_tuple] = None
                return None

            # Higher residual energy with no larger cost dominates.
            ordered = sorted(new_states.items(), key=lambda z: -z[0])
            pruned = {}
            best_higher_cost = float("inf")
            for res, val in ordered:
                c = val[0]
                if c < best_higher_cost - EPS:
                    pruned[res] = val
                    best_higher_cost = c
            states = pruned

        last = chain_tuple[-1]
        need_return = return_energy[last]
        best = None
        for residual, (cost_so_far, plan) in states.items():
            if residual >= need_return:
                if best is None or cost_so_far < best[0] - EPS:
                    best = (cost_so_far, plan)

        if best is None:
            if len(chain_cache) < CHAIN_CACHE_LIMIT:
                chain_cache[chain_tuple] = None
            return None

        if len(chain_cache) < CHAIN_CACHE_LIMIT:
            chain_cache[chain_tuple] = best
        return best

    # ------------------------------------------------------------------
    # Assignment-level objective.
    # ------------------------------------------------------------------
    def canonical(chains):
        z = [tuple(sorted(ch)) for ch in chains if len(ch) > 0]
        z.sort()
        return tuple(z)

    assignment_cache = {}
    ASSIGN_CACHE_LIMIT = 350000

    def assignment_cost(chains):
        cached = assignment_cache.get(chains)
        if cached is not None:
            return cached

        if len(chains) == 0 or len(chains) > max_buses:
            result = float("inf")
        else:
            total = fixed_fee * len(chains)
            feasible = True
            for ch in chains:
                res = optimize_chain(ch)
                if res is None:
                    feasible = False
                    break
                total += res[0]
            result = total if feasible else float("inf")

        if len(assignment_cache) >= ASSIGN_CACHE_LIMIT:
            assignment_cache.clear()
        assignment_cache[chains] = result
        return result

    # ------------------------------------------------------------------
    # Decode predecessor bytes from the chronological beam DP.
    # ------------------------------------------------------------------
    def chains_from_path(path_bytes):
        if len(path_bytes) < 2 * n:
            return None

        preds = [-2] * n
        for t in range(n):
            code = path_bytes[2 * t]
            preds[t] = -1 if code == 0 else code - 1

        succs = {}
        for child, pred in enumerate(preds):
            if pred >= 0:
                if pred >= child or pred in succs:
                    return None
                succs[pred] = child
            elif pred != -1:
                return None

        starts_here = [i for i, pred in enumerate(preds) if pred == -1]
        used = set()
        chains = []

        for s in starts_here:
            chain = []
            cur = s
            while cur is not None:
                if cur in used:
                    return None
                used.add(cur)
                chain.append(cur)
                cur = succs.get(cur)
            chains.append(tuple(chain))

        if len(used) != n:
            return None
        return chains

    suffix_uses = [0] * (n + 1)
    for i in range(n - 1, -1, -1):
        suffix_uses[i] = suffix_uses[i + 1] + uses[i]

    # ------------------------------------------------------------------
    # Chronological beam DP over assignments to at most max_buses chains.
    # ------------------------------------------------------------------
    def run_beam(
        beam_limit,
        price_factor,
        road_estimate,
        deadline,
    ):
        states = {(): (0.0, b"")}
        local_limit = max(500, int(beam_limit))

        for j in range(n):
            if time.monotonic() > deadline:
                local_limit = min(local_limit, 2200)

            new_states = {}
            start_j = starts[j]
            req_j = required[j]
            use_j = uses[j]

            for bus_tuple, (cost_so_far, path_bytes) in states.items():
                # Continue an existing vehicle.
                for bi, (last_trip, residual) in enumerate(bus_tuple):
                    if (
                        ends[last_trip] + direct_time[last_trip][j]
                        <= start_j
                    ):
                        arrival = (
                            residual - direct_energy[last_trip][j]
                        )
                        if arrival >= req_j:
                            new_res = arrival - use_j
                            lst = list(bus_tuple)
                            lst[bi] = (j, new_res)
                            nb = tuple(sorted(lst))
                            nc = cost_so_far
                            np = path_bytes + bytes((last_trip + 1, 0))
                            old = new_states.get(nb)
                            if old is None or nc < old[0] - EPS:
                                new_states[nb] = (nc, np)

                    station_arr_energy = (
                        residual - to_station_energy[last_trip]
                    )
                    if station_arr_energy >= 0:
                        station_arr_time = (
                            ends[last_trip]
                            + to_station_time[last_trip]
                        )
                        duration = (
                            Q - station_arr_energy
                        ) / charge_rate
                        charge_end = station_arr_time + duration
                        if (
                            charge_end + from_station_time[j]
                            <= start_j + EPS
                        ):
                            arrival2 = Q - from_station_energy[j]
                            if arrival2 >= req_j:
                                new_res = arrival2 - use_j
                                add = charging_cost(
                                    station_arr_time,
                                    station_arr_energy,
                                )
                                nc = cost_so_far + add
                                lst = list(bus_tuple)
                                lst[bi] = (j, new_res)
                                nb = tuple(sorted(lst))
                                np = path_bytes + bytes(
                                    (last_trip + 1, 1)
                                )
                                old = new_states.get(nb)
                                if old is None or nc < old[0] - EPS:
                                    new_states[nb] = (nc, np)

                # Start a new vehicle from the depot.
                if len(bus_tuple) < max_buses:
                    if dep_time[j] <= start_j:
                        arrival = Q - dep_energy[j]
                        if arrival >= req_j:
                            new_res = arrival - use_j
                            lst = list(bus_tuple)
                            lst.append((j, new_res))
                            nb = tuple(sorted(lst))
                            nc = cost_so_far + fixed_fee
                            np = path_bytes + bytes((0, 2))
                            old = new_states.get(nb)
                            if old is None or nc < old[0] - EPS:
                                new_states[nb] = (nc, np)

            if not new_states:
                return []

            if len(new_states) > local_limit:
                remaining_uses = suffix_uses[j + 1]
                remaining_count = n - j - 1

                ranked = []
                for bus_tuple, (cost_so_far, path_bytes) in new_states.items():
                    active_energy = sum(e[1] for e in bus_tuple)
                    unused_buses = max_buses - len(bus_tuple)
                    available = (
                        active_energy
                        + unused_buses * max(0, Q - 15000)
                    )
                    needed = (
                        remaining_uses
                        + remaining_count * road_estimate
                        + max_buses * 15000
                    )
                    deficit = max(0, needed - available)
                    score = (
                        cost_so_far
                        + price_factor
                        * avg_rate_per_wh
                        * deficit
                    )
                    ranked.append(
                        (
                            score,
                            cost_so_far,
                            -available,
                            bus_tuple,
                            path_bytes,
                        )
                    )

                ranked.sort(key=lambda z: (z[0], z[1], z[2]))
                kept = {}
                for _, c, _, bt, pb in ranked[:local_limit]:
                    kept[bt] = (c, pb)
                states = kept
            else:
                states = new_states

        complete = []
        for bus_tuple, (cost_so_far, path_bytes) in states.items():
            ok = True
            for last_trip, residual in bus_tuple:
                if residual < return_energy[last_trip]:
                    ok = False
                    break
            if ok:
                complete.append((cost_so_far, bus_tuple, path_bytes))

        complete.sort(key=lambda z: z[0])
        return complete

    assignment_candidates = {}

    def register_assignment(chains):
        sig = canonical(chains)
        if len(sig) == 0 or len(sig) > max_buses:
            return False
        c = assignment_cost(sig)
        if not math.isfinite(c):
            return False
        old = assignment_candidates.get(sig)
        if old is None or c < old:
            assignment_candidates[sig] = c
        return True

    def collect_complete_states(complete_states):
        if not complete_states:
            return
        seen_local = set()
        unique_count = 0
        scan_limit = min(len(complete_states), 12000)

        for k in range(scan_limit):
            _, _, path_bytes = complete_states[k]
            chains = chains_from_path(path_bytes)
            if chains is None:
                continue

            sig = canonical(chains)
            if sig in seen_local:
                continue
            seen_local.add(sig)

            if len(sig) == 0 or len(sig) > max_buses:
                continue

            c = assignment_cost(sig)
            if math.isfinite(c):
                old = assignment_candidates.get(sig)
                if old is None or c < old:
                    assignment_candidates[sig] = c
                unique_count += 1
                if unique_count >= 850:
                    break

    # ------------------------------------------------------------------
    # Randomized greedy constructor. It supplies an early feasible seed
    # and a fallback if the beam is interrupted.
    # ------------------------------------------------------------------
    def greedy_path(rng):
        bus_tuple = ()
        path = bytearray()

        for j in range(n):
            options = []
            req_j = required[j]
            start_j = starts[j]
            use_j = uses[j]

            for bi, (last_trip, residual) in enumerate(bus_tuple):
                if (
                    ends[last_trip] + direct_time[last_trip][j]
                    <= start_j
                ):
                    arrival = residual - direct_energy[last_trip][j]
                    if arrival >= req_j:
                        new_res = arrival - use_j
                        lst = list(bus_tuple)
                        lst[bi] = (j, new_res)
                        nb = tuple(sorted(lst))
                        options.append((0.0, nb, last_trip + 1, 0))

                st_arr_e = residual - to_station_energy[last_trip]
                if st_arr_e >= 0:
                    st_arr_t = (
                        ends[last_trip] + to_station_time[last_trip]
                    )
                    ce = st_arr_t + (Q - st_arr_e) / charge_rate
                    if (
                        ce + from_station_time[j]
                        <= start_j + EPS
                    ):
                        arr2 = Q - from_station_energy[j]
                        if arr2 >= req_j:
                            new_res = arr2 - use_j
                            add = charging_cost(st_arr_t, st_arr_e)
                            lst = list(bus_tuple)
                            lst[bi] = (j, new_res)
                            nb = tuple(sorted(lst))
                            options.append(
                                (add, nb, last_trip + 1, 1)
                            )

            if len(bus_tuple) < max_buses and dep_time[j] <= start_j:
                arrival = Q - dep_energy[j]
                if arrival >= req_j:
                    new_res = arrival - use_j
                    lst = list(bus_tuple)
                    lst.append((j, new_res))
                    nb = tuple(sorted(lst))
                    options.append((fixed_fee, nb, 0, 2))

            if not options:
                return None

            scored = []
            for immediate, nb, pred_code, mode in options:
                available = (
                    sum(e[1] for e in nb)
                    + (max_buses - len(nb)) * max(0, Q - 15000)
                )
                needed = (
                    suffix_uses[j + 1]
                    + (n - j - 1) * 4500
                    + max_buses * 15000
                )
                deficit = max(0, needed - available)
                score = (
                    immediate
                    + 0.60 * avg_rate_per_wh * deficit
                    + rng.random() * 9.0
                )
                scored.append((score, nb, pred_code, mode))

            scored.sort(key=lambda z: z[0])
            top = scored[: min(4, len(scored))]

            if rng.random() < 0.58:
                chosen = top[0]
            else:
                chosen = rng.choice(top)

            _, bus_tuple, pred_code, mode = chosen
            path.append(pred_code)
            path.append(mode)

        for last_trip, residual in bus_tuple:
            if residual < return_energy[last_trip]:
                return None
        return bytes(path)

    # Obtain at least one feasible seed quickly.
    greedy_rng = random.Random(3482023)
    greedy_deadline = min(hard_deadline - 8.0, time.monotonic() + 12.0)
    greedy_attempts = 0
    while (
        time.monotonic() < greedy_deadline
        and greedy_attempts < 500
        and len(assignment_candidates) < 4
    ):
        greedy_attempts += 1
        p = greedy_path(greedy_rng)
        if p is None:
            continue
        chains = chains_from_path(p)
        if chains is not None:
            register_assignment(chains)

    # ------------------------------------------------------------------
    # Diversified beam runs.
    # ------------------------------------------------------------------
    if work_budget > 420.0:
        beam_configs = [
            (35000, 1.00, 4000),
            (70000, 0.35, 3000),
            (60000, 2.30, 8500),
            (50000, 1.20, 12000),
        ]
    elif work_budget > 180.0:
        beam_configs = [
            (35000, 1.00, 4000),
            (55000, 0.40, 3000),
            (45000, 2.20, 9000),
        ]
    elif work_budget > 70.0:
        beam_configs = [
            (25000, 1.00, 4000),
            (35000, 0.45, 3000),
        ]
    else:
        beam_configs = [
            (12000, 1.00, 4000),
        ]

    for idx, (bw, pf, re) in enumerate(beam_configs):
        now = time.monotonic()
        if idx > 0 and now >= beam_deadline - 8.0:
            break

        if idx == 0:
            run_deadline = beam_deadline
        else:
            run_deadline = min(
                beam_deadline,
                time.monotonic() + 125.0,
            )

        completed = run_beam(bw, pf, re, run_deadline)
        collect_complete_states(completed)

        if time.monotonic() >= hard_deadline - 30.0:
            break

    # Extended greedy fallback only if necessary.
    if not assignment_candidates:
        fallback_deadline = min(
            hard_deadline - 10.0,
            time.monotonic() + 90.0,
        )
        attempts = 0
        while (
            time.monotonic() < fallback_deadline
            and attempts < 8000
        ):
            attempts += 1
            p = greedy_path(greedy_rng)
            if p is None:
                continue
            chains = chains_from_path(p)
            if chains is None:
                continue
            register_assignment(chains)
            if len(assignment_candidates) >= 5 and attempts > 300:
                break

    if not assignment_candidates:
        raise RuntimeError("No feasible schedule could be constructed")

    ranked_initial = sorted(
        assignment_candidates.items(),
        key=lambda z: z[1],
    )
    global_best_sig, global_best_cost = ranked_initial[0]

    # ------------------------------------------------------------------
    # Local neighborhoods with exact chain re-optimization.
    # ------------------------------------------------------------------
    def improve_descent(input_chains, max_iters, deadline):
        cur = canonical(input_chains)
        cur_cost = assignment_cost(cur)
        if not math.isfinite(cur_cost):
            return cur, cur_cost

        for _ in range(max_iters):
            if time.monotonic() > deadline:
                break

            best_cost = cur_cost
            best_sig = None

            def consider(trial):
                nonlocal best_cost, best_sig
                if time.monotonic() > deadline:
                    return
                cs = canonical(trial)
                if cs == cur or len(cs) == 0 or len(cs) > max_buses:
                    return
                c = assignment_cost(cs)
                if c < best_cost - 1.0e-6:
                    best_cost = c
                    best_sig = cs

            nc = len(cur)

            # Merge two chains.
            for a in range(nc):
                for b in range(a + 1, nc):
                    merged = tuple(sorted(cur[a] + cur[b]))
                    trial = [
                        cur[k]
                        for k in range(nc)
                        if k != a and k != b
                    ]
                    trial.append(merged)
                    consider(trial)

            # Split a chain.
            if nc < max_buses:
                for a in range(nc):
                    ca = cur[a]
                    for cut in range(1, len(ca)):
                        trial = list(cur)
                        trial[a] = ca[:cut]
                        trial.append(ca[cut:])
                        consider(trial)

            # Single-trip swaps between chains.
            for a in range(nc):
                ca = cur[a]
                for b in range(a + 1, nc):
                    cb = cur[b]
                    for ia in range(len(ca)):
                        for ib in range(len(cb)):
                            na = list(ca)
                            nb = list(cb)
                            na[ia], nb[ib] = nb[ib], na[ia]
                            trial = list(cur)
                            trial[a] = tuple(sorted(na))
                            trial[b] = tuple(sorted(nb))
                            consider(trial)

            # Single-trip relocations.
            for a in range(nc):
                ca = cur[a]
                for idx_t in range(len(ca)):
                    trip_x = ca[idx_t]
                    remain = ca[:idx_t] + ca[idx_t + 1 :]
                    for b in range(nc):
                        if a == b:
                            continue
                        trial = list(cur)
                        trial[a] = remain
                        trial[b] = tuple(
                            sorted(cur[b] + (trip_x,))
                        )
                        consider(trial)

            # Two-trip segment relocations.
            for a in range(nc):
                ca = cur[a]
                if len(ca) < 2:
                    continue
                for ia in range(len(ca) - 1):
                    seg = ca[ia : ia + 2]
                    remain = ca[:ia] + ca[ia + 2 :]
                    for b in range(nc):
                        if a == b:
                            continue
                        trial = list(cur)
                        trial[a] = remain
                        trial[b] = tuple(sorted(cur[b] + seg))
                        consider(trial)

            # Suffix crossovers.
            for a in range(nc):
                ca = cur[a]
                for b in range(a + 1, nc):
                    cb = cur[b]
                    for ia in range(len(ca) + 1):
                        for ib in range(len(cb) + 1):
                            na = tuple(sorted(ca[:ia] + cb[ib:]))
                            nb = tuple(sorted(cb[:ib] + ca[ia:]))
                            trial = list(cur)
                            trial[a] = na
                            trial[b] = nb
                            consider(trial)
                            if time.monotonic() > deadline:
                                break
                        if time.monotonic() > deadline:
                            break
                    if time.monotonic() > deadline:
                        break
                if time.monotonic() > deadline:
                    break

            if best_sig is None:
                break
            cur = best_sig
            cur_cost = best_cost

        return cur, cur_cost

    def anneal(
        start_chains,
        deadline,
        seed,
        temp_start,
        max_steps=140000,
    ):
        current = canonical(start_chains)
        current_cost = assignment_cost(current)
        best = current
        best_cost = current_cost

        if not math.isfinite(current_cost):
            return best, best_cost

        rng = random.Random(seed)
        temp_end = 0.025

        for step in range(max_steps):
            if (step & 127) == 0 and time.monotonic() > deadline:
                break

            trial = list(current)
            nc = len(trial)
            if nc == 0:
                break

            frac = float(step) / max(1, max_steps - 1)
            temperature = temp_start * (
                (temp_end / temp_start) ** frac
            )

            move = rng.random()

            if move < 0.29 and nc >= 2:
                a, b = rng.sample(range(nc), 2)
                ca = trial[a]
                cb = trial[b]
                if ca and cb:
                    ia = rng.randrange(len(ca))
                    ib = rng.randrange(len(cb))
                    na = list(ca)
                    nb = list(cb)
                    na[ia], nb[ib] = nb[ib], na[ia]
                    trial[a] = tuple(sorted(na))
                    trial[b] = tuple(sorted(nb))

            elif move < 0.51:
                a = rng.randrange(nc)
                ca = trial[a]
                if not ca:
                    continue
                ia = rng.randrange(len(ca))
                trip_x = ca[ia]
                remain = ca[:ia] + ca[ia + 1 :]

                if nc < max_buses and rng.random() < 0.16:
                    trial[a] = remain
                    trial.append((trip_x,))
                elif nc >= 2:
                    choices = [z for z in range(nc) if z != a]
                    b = rng.choice(choices)
                    trial[a] = remain
                    trial[b] = tuple(
                        sorted(trial[b] + (trip_x,))
                    )
                else:
                    continue

            elif move < 0.71 and nc >= 2:
                a, b = rng.sample(range(nc), 2)
                ca = trial[a]
                cb = trial[b]
                ia = rng.randrange(len(ca) + 1)
                ib = rng.randrange(len(cb) + 1)
                trial[a] = tuple(sorted(ca[:ia] + cb[ib:]))
                trial[b] = tuple(sorted(cb[:ib] + ca[ia:]))

            elif move < 0.86:
                if nc >= 2:
                    a = rng.randrange(nc)
                    ca = trial[a]
                    if len(ca) >= 2:
                        seg_len = (
                            2
                            if len(ca) == 2 or rng.random() < 0.72
                            else 3
                        )
                        if seg_len > len(ca):
                            seg_len = len(ca)
                        ia = rng.randrange(
                            len(ca) - seg_len + 1
                        )
                        seg = ca[ia : ia + seg_len]
                        remain = ca[:ia] + ca[ia + seg_len :]
                        choices = [
                            z for z in range(nc) if z != a
                        ]
                        b = rng.choice(choices)
                        trial[a] = remain
                        trial[b] = tuple(
                            sorted(trial[b] + seg)
                        )
                    elif nc < max_buses:
                        trip_x = ca[0]
                        trial[a] = ()
                        trial.append((trip_x,))
                    else:
                        continue
                else:
                    continue

            else:
                if nc < max_buses and rng.random() < 0.55:
                    candidates = [
                        z
                        for z in range(nc)
                        if len(trial[z]) >= 2
                    ]
                    if not candidates:
                        continue
                    a = rng.choice(candidates)
                    ca = trial[a]
                    cut = rng.randrange(1, len(ca))
                    trial[a] = ca[:cut]
                    trial.append(ca[cut:])
                elif nc >= 2:
                    a, b = rng.sample(range(nc), 2)
                    merged = tuple(sorted(trial[a] + trial[b]))
                    trial = [
                        trial[k]
                        for k in range(len(trial))
                        if k != a and k != b
                    ]
                    trial.append(merged)
                else:
                    continue

            cand_sig = canonical(trial)
            if (
                cand_sig == current
                or len(cand_sig) == 0
                or len(cand_sig) > max_buses
            ):
                continue

            cand_cost = assignment_cost(cand_sig)
            if not math.isfinite(cand_cost):
                continue

            delta = cand_cost - current_cost
            accept = False
            if delta <= 0.0:
                accept = True
            else:
                try:
                    accept = (
                        rng.random()
                        < math.exp(
                            -delta / max(temperature, 1.0e-9)
                        )
                    )
                except OverflowError:
                    accept = False

            if accept:
                current = cand_sig
                current_cost = cand_cost
                if cand_cost < best_cost - EPS:
                    best = cand_sig
                    best_cost = cand_cost

        return best, best_cost

    local_deadline = hard_deadline - 4.0

    # Initial descent from the best beam/greedy candidate.
    if time.monotonic() < local_deadline - 2.0:
        d_sig, d_cost = improve_descent(
            global_best_sig,
            8,
            min(local_deadline, time.monotonic() + 120.0),
        )
        if math.isfinite(d_cost) and d_cost < global_best_cost:
            global_best_sig = d_sig
            global_best_cost = d_cost

    # Multiple annealing rounds from different strong seeds.
    round_index = 0
    max_rounds = 5
    temps = [35.0, 70.0, 18.0, 50.0, 25.0]

    while (
        time.monotonic() < local_deadline - 12.0
        and round_index < max_rounds
    ):
        remaining_rounds = max_rounds - round_index
        remaining_time = local_deadline - time.monotonic()
        per_round = max(
            20.0,
            remaining_time / max(1, remaining_rounds),
        )
        sa_deadline = min(
            local_deadline - 6.0,
            time.monotonic() + per_round,
        )

        if round_index == 0:
            sa_start = global_best_sig
        elif round_index == 1 and len(ranked_initial) > 1:
            sa_start = ranked_initial[1][0]
        elif round_index == 2 and len(ranked_initial) > 2:
            sa_start = ranked_initial[2][0]
        else:
            sa_start = global_best_sig

        sa_sig, sa_cost = anneal(
            sa_start,
            sa_deadline,
            seed=2023061748 + 7919 * round_index,
            temp_start=temps[round_index % len(temps)],
            max_steps=150000,
        )

        if (
            math.isfinite(sa_cost)
            and sa_cost < global_best_cost - EPS
        ):
            global_best_sig = sa_sig
            global_best_cost = sa_cost

        if time.monotonic() < local_deadline - 8.0:
            d_sig, d_cost = improve_descent(
                sa_sig,
                3,
                min(
                    local_deadline - 4.0,
                    time.monotonic() + 45.0,
                ),
            )
            if (
                math.isfinite(d_cost)
                and d_cost < global_best_cost - EPS
            ):
                global_best_sig = d_sig
                global_best_cost = d_cost

        round_index += 1

    # Final descent from the global best.
    if time.monotonic() < local_deadline - 1.0:
        d_sig, d_cost = improve_descent(
            global_best_sig,
            4,
            local_deadline,
        )
        if math.isfinite(d_cost) and d_cost < global_best_cost:
            global_best_sig = d_sig
            global_best_cost = d_cost

    final_chains = canonical(global_best_sig)
    final_cost = assignment_cost(final_chains)
    if not math.isfinite(final_cost):
        final_chains = canonical(ranked_initial[0][0])
        final_cost = ranked_initial[0][1]
        global_best_cost = final_cost

    flat = [t for ch in final_chains for t in ch]
    if len(flat) != n or set(flat) != set(range(n)):
        final_chains = canonical(ranked_initial[0][0])
        final_cost = ranked_initial[0][1]

    # ------------------------------------------------------------------
    # Materialize the selected trips, connection types, arrival energies,
    # charging intervals, and recomputed objective.
    # ------------------------------------------------------------------
    def build_vehicle_record(chain_tuple, vehicle_index):
        opt = optimize_chain(chain_tuple)
        if opt is None:
            return None

        _, charge_after_tuple = opt
        charge_after = set(charge_after_tuple)

        m = len(chain_tuple)
        first = chain_tuple[0]
        arrival = Q - dep_energy[first]

        trip_records = []
        charging_events = []
        total_charge_cost = 0.0
        final_return_energy = None

        for pos in range(m):
            trip_idx = chain_tuple[pos]

            if arrival < required[trip_idx]:
                return None

            after_trip = arrival - uses[trip_idx]

            trip_records.append(
                {
                    "order": pos,
                    "trip": trip_numbers[trip_idx],
                    "trip_id": trip_numbers[trip_idx],
                    "origin": origins[trip_idx],
                    "destination": dests[trip_idx],
                    "start_seconds": starts[trip_idx],
                    "end_seconds": ends[trip_idx],
                    "arrival_energy_wh": int(arrival),
                    "energy_after_trip_wh": int(after_trip),
                }
            )

            if pos == m - 1:
                ret_energy = (
                    after_trip - return_energy[trip_idx]
                )
                if ret_energy < 0:
                    return None
                final_return_energy = int(ret_energy)
                break

            nxt = chain_tuple[pos + 1]

            if trip_idx in charge_after:
                st_arr_energy = (
                    after_trip - to_station_energy[trip_idx]
                )
                if st_arr_energy < 0:
                    return None

                st_arr_time = (
                    ends[trip_idx] + to_station_time[trip_idx]
                )
                duration = (
                    Q - st_arr_energy
                ) / charge_rate
                charge_start = float(st_arr_time)
                charge_end = charge_start + duration

                if (
                    charge_end + from_station_time[nxt]
                    > starts[nxt] + 1.0e-6
                ):
                    return None

                event_cost = charging_cost(
                    st_arr_time, st_arr_energy
                )
                total_charge_cost += event_cost

                charging_events.append(
                    {
                        "order": len(charging_events),
                        "after_trip": trip_numbers[trip_idx],
                        "station": station,
                        "station_arrival_seconds": int(st_arr_time),
                        "charge_start_seconds": charge_start,
                        "charge_end_seconds": charge_end,
                        "charge_duration_seconds": duration,
                        "energy_before_wh": int(st_arr_energy),
                        "energy_after_wh": int(Q),
                        "charge_cost_cny": round(event_cost, 6),
                    }
                )

                arrival = Q - from_station_energy[nxt]
                if arrival < required[nxt]:
                    return None
            else:
                if (
                    ends[trip_idx] + direct_time[trip_idx][nxt]
                    > starts[nxt]
                ):
                    return None
                arrival = (
                    after_trip - direct_energy[trip_idx][nxt]
                )
                if arrival < required[nxt]:
                    return None

        if final_return_energy is None:
            return None

        vehicle = {
            "vehicle_index": vehicle_index,
            "departure_depot": depot,
            "return_depot": depot,
            "trip_ids": [trip_numbers[t] for t in chain_tuple],
            "trip_sequence": trip_records,
            "charging_events": charging_events,
            "return_energy_after_travel_wh": int(final_return_energy),
            "charging_cost_cny": round(total_charge_cost, 6),
            "fixed_cost_cny": round(fixed_fee, 6),
        }
        return vehicle, total_charge_cost

    final_chains_list = [
        tuple(ch) for ch in final_chains if len(ch) > 0
    ]
    final_chains_list.sort(
        key=lambda ch: (
            starts[ch[0]] if ch else 10**18,
            trip_numbers[ch[0]] if ch else 10**18,
        )
    )

    vehicles = []
    total_charging_cost = 0.0
    for vi, chain_tuple in enumerate(final_chains_list):
        built = build_vehicle_record(chain_tuple, vi)
        if built is None:
            # Last-resort recovery to the best already evaluated assignment.
            final_chains_list = [
                tuple(ch)
                for ch in canonical(ranked_initial[0][0])
                if len(ch) > 0
            ]
            final_chains_list.sort(
                key=lambda ch: (
                    starts[ch[0]],
                    trip_numbers[ch[0]],
                )
            )
            vehicles = []
            total_charging_cost = 0.0
            for vj, ch2 in enumerate(final_chains_list):
                built2 = build_vehicle_record(ch2, vj)
                if built2 is None:
                    raise RuntimeError(
                        "Final selected schedule failed validation"
                    )
                veh2, cost2 = built2
                vehicles.append(veh2)
                total_charging_cost += cost2
            break

        veh, veh_charge_cost = built
        vehicles.append(veh)
        total_charging_cost += veh_charge_cost

    total_fixed_cost = fixed_fee * len(vehicles)
    total_objective = total_fixed_cost + total_charging_cost

    decisions = {
        "units": {
            "time": "seconds after local midnight",
            "energy": "Wh",
            "money": "CNY",
        },
        "objective_cny": round(total_objective, 6),
        "fixed_cost_cny": round(total_fixed_cost, 6),
        "charging_cost_cny": round(total_charging_cost, 6),
        "number_of_vehicles": len(vehicles),
        "vehicles": vehicles,
    }

    output = {
        "problem_id": data.get("problem_id", "P0348"),
        "schema_version": "benchmark.template.v1",
        "instance_sha256": instance_sha256,
        "decisions": decisions,
    }

    tmp_path = output_path + ".tmp"
    with open(tmp_path, "w", encoding="utf-8") as f:
        json.dump(output, f, ensure_ascii=False, indent=2)
    os.replace(tmp_path, output_path)


if __name__ == "__main__":
    solve(sys.argv[1], sys.argv[2])
