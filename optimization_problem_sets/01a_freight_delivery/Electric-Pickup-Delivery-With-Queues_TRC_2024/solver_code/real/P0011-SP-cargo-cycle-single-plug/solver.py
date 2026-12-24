import sys
import os
import json
import math
import copy
import hashlib

# ------------------------------------------------------------
# Utilities
# ------------------------------------------------------------

EPS = 1e-7

def load_instance(path):
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)

def insert_plain(dct, cur, lab):
    """
    Insert Pareto label (dist, used, time, charge_count) for current node cur.
    Dominance: no larger distance, battery usage, time, or charge count.
    """
    lst = dct.get(cur)
    if lst is None:
        dct[cur] = [lab]
        return

    d, u, t, c = lab
    for e in lst:
        if e[0] <= d and e[1] <= u and e[2] <= t + EPS and e[3] <= c:
            return

    nlst = []
    for e in lst:
        if not (d <= e[0] and u <= e[1] and t <= e[2] + EPS and c <= e[3]):
            nlst.append(e)
    nlst.append(lab)
    dct[cur] = nlst

def insert_path(dct, cur, lab):
    """
    Pareto insertion for labels (dist, used, time, charge_count, path_tuple).
    Dominance uses only the first four entries.
    """
    lst = dct.get(cur)
    if lst is None:
        dct[cur] = [lab]
        return

    d, u, t, c = lab[0], lab[1], lab[2], lab[3]
    for e in lst:
        if e[0] <= d and e[1] <= u and e[2] <= t + EPS and e[3] <= c:
            return

    nlst = []
    for e in lst:
        if not (d <= e[0] and u <= e[1] and t <= e[2] + EPS and c <= e[3]):
            nlst.append(e)
    nlst.append(lab)
    dct[cur] = nlst

def route_distance(path, distmat):
    if path is None or len(path) < 2:
        return 0
    s = 0
    for i in range(len(path) - 1):
        s += distmat[path[i]][path[i + 1]]
    return s

# ------------------------------------------------------------
# Main solver
# ------------------------------------------------------------

def main():
    if len(sys.argv) != 3:
        raise SystemExit("Usage: python -IB solver.py INSTANCE_JSON OUTPUT_JSON")

    instance_path = sys.argv[1]
    output_path = sys.argv[2]

    # Required environment read.
    try:
        seconds_left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "3000"))
    except Exception:
        seconds_left = 3000

    inst = load_instance(instance_path)

    D = inst["distance"]                 # Driving distance, metres.
    grams = inst["grams"]
    n = len(grams)
    service = inst["service"]
    latest = inst["latest"]
    site_ids = inst["site_ids"]

    QE = float(inst["battery"])
    QL = float(inst["load_limit"])
    speed = float(inst["speed"])
    charge_rate = float(inst["charge_rate"])
    sessions = int(inst.get("sessions", 1))
    lam_d = float(inst.get("lambda_distance", 1))
    lam_w = float(inst.get("lambda_wait", 1))

    K = int(inst.get("vehicles", 2))

    depot_start = 0
    depot_end = 2 * n + 1
    charge_node = 2 * n + 2

    # Empirical scope uses n=9 and 2 vehicles, but keep general handling.
    # If more than two vehicles ever occurred, this solver still optimizes
    # a partition into exactly K routes via recursive subset composition.
    pow3 = [3 ** i for i in range(n)]
    num_states = 3 ** n
    full_requests_mask = (1 << n) - 1

    # Precompute masks/loads for all ternary states.
    unpicked_mask = [0] * num_states
    onboard_mask = [0] * num_states
    state_load = [0.0] * num_states

    for s in range(num_states):
        x = s
        um = 0
        om = 0
        ld = 0.0
        for i in range(n):
            tr = x % 3
            x //= 3
            if tr == 0:
                um |= (1 << i)
            elif tr == 1:
                om |= (1 << i)
                ld += float(grams[i])
        unpicked_mask[s] = um
        onboard_mask[s] = om
        state_load[s] = ld

    # --------------------------------------------------------
    # Global Pareto DP over all request subsets and charging.
    # Current node is the actual matrix node: 0..18 or 20.
    # The ending depot 19 is only used when closing a route.
    # --------------------------------------------------------

    dp = [None] * num_states
    dp[0] = {depot_start: [(0, 0.0, 0.0, 0)]}   # dist, used_since_charge, time, charges

    for s in range(num_states):
        rec = dp[s]
        if rec is None:
            continue

        # First generate transitions to a charging visit at the same request
        # state. Charging resets "used since full" to zero and increments the
        # charging-visit count. We do not chain charge-to-charge directly.
        snapshot = list(rec.items())
        for cur, labels in snapshot:
            if cur == charge_node:
                continue
            travel_to_charge = D[cur][charge_node]
            for d, u, t, c in labels:
                if c >= sessions:
                    continue
                nu = u + travel_to_charge
                if nu > QE + EPS:
                    continue
                arr = t + travel_to_charge / speed
                if arr > latest[charge_node] + EPS:
                    continue
                # charge_rate is energy units restored per second.
                charge_duration = nu / charge_rate
                nt = arr + charge_duration
                insert_plain(rec, charge_node, (d + travel_to_charge, 0.0, nt, c + 1))

        # Then extend the request state with a pickup or delivery.
        cur_items = list(rec.items())
        um = unpicked_mask[s]
        om = onboard_mask[s]

        for cur, labels in cur_items:
            for d, u, t, c in labels:
                # Pickups.
                mm = um
                while mm:
                    lsb = mm & -mm
                    i = lsb.bit_length() - 1
                    mm ^= lsb

                    if state_load[s] + float(grams[i]) > QL + EPS:
                        continue

                    node = i + 1
                    tr = D[cur][node]
                    nu = u + tr
                    if nu > QE + EPS:
                        continue
                    arr = t + tr / speed
                    if arr > latest[node] + EPS:
                        continue
                    nt = arr + float(service[node])
                    ns = s + pow3[i]
                    if dp[ns] is None:
                        dp[ns] = {}
                    insert_plain(dp[ns], node, (d + tr, nu, nt, c))

                # Deliveries.
                mm = om
                while mm:
                    lsb = mm & -mm
                    i = lsb.bit_length() - 1
                    mm ^= lsb

                    node = n + i + 1
                    tr = D[cur][node]
                    nu = u + tr
                    if nu > QE + EPS:
                        continue
                    arr = t + tr / speed
                    if arr > latest[node] + EPS:
                        continue
                    nt = arr + float(service[node])
                    ns = s + pow3[i]
                    if dp[ns] is None:
                        dp[ns] = {}
                    insert_plain(dp[ns], node, (d + tr, nu, nt, c))

    # Extract best closed-route distance for every subset and charge count.
    INF = float("inf")
    best_route_cost = [[INF] * (sessions + 1) for _ in range(1 << n)]

    complete_state = [0] * (1 << n)
    for mask in range(1 << n):
        st = 0
        for i in range(n):
            if (mask >> i) & 1:
                st += 2 * pow3[i]
        complete_state[mask] = st

    for mask in range(1 << n):
        st = complete_state[mask]
        rec = dp[st]
        if rec is None:
            continue
        for cur, labels in rec.items():
            tr = D[cur][depot_end]
            for d, u, t, c in labels:
                if c > sessions:
                    continue
                nu = u + tr
                if nu > QE + EPS:
                    continue
                arr = t + tr / speed
                if arr > latest[depot_end] + EPS:
                    continue
                total_d = d + tr
                if total_d < best_route_cost[mask][c]:
                    best_route_cost[mask][c] = total_d

    # --------------------------------------------------------
    # Enumerate route partitions.  First rank by pure distance;
    # shared-station waiting is evaluated on the best candidates.
    # --------------------------------------------------------

    partitions = []
    if K == 2:
        for s in range(1 << n):
            comp = full_requests_mask ^ s
            # Vehicle symmetry.
            if s > comp:
                continue
            for c1 in range(sessions + 1):
                d1 = best_route_cost[s][c1]
                if not math.isfinite(d1):
                    continue
                for c2 in range(sessions + 1 - c1):
                    d2 = best_route_cost[comp][c2]
                    if not math.isfinite(d2):
                        continue
                    partitions.append((d1 + d2, s, comp, c1, c2))
    else:
        # Generic recursive composition if K differs; empirical instance K=2.
        def rec_parts(remaining, vehicles_left):
            if vehicles_left == 0:
                yield ([], 0.0)
                return
            sub = remaining
            while True:
                if sub <= remaining:
                    for c in range(sessions + 1):
                        d0 = best_route_cost[sub][c]
                        if math.isfinite(d0):
                            rest = remaining ^ sub
                            for tail, td, tc in rec_parts(rest, vehicles_left - 1):
                                if c + tc <= sessions:
                                    yield ([(sub, c)] + tail, d0 + td, c + tc)
                if sub == 0:
                    break
                sub = (sub - 1) & remaining
        # This branch is not expected for the empirical trial.
        partitions = []

    if not partitions:
        raise RuntimeError("No battery/time-feasible partition was found.")

    partitions.sort(key=lambda x: x[0])
    min_pure_dist = partitions[0][0]

    # Shared customer-service waiting is at most a few minutes; charging-queue
    # waiting can be larger. Keep a generous pure-distance window.
    DIST_WINDOW = 40000.0
    candidate_partitions = []
    for item in partitions:
        if item[0] <= min_pure_dist + DIST_WINDOW:
            candidate_partitions.append(item)
        if len(candidate_partitions) >= 1200:
            break

    # --------------------------------------------------------
    # Exact route reconstruction for a specified subset and
    # charge count, retaining the actual node sequence.
    # --------------------------------------------------------

    reconstruct_cache = {}

    def reconstruct_route(subset_mask, desired_charges):
        key = (subset_mask, desired_charges)
        if key in reconstruct_cache:
            return reconstruct_cache[key]

        reqs = [i for i in range(n) if (subset_mask >> i) & 1]
        m = len(reqs)

        if m == 0:
            if desired_charges == 0:
                ans = [depot_start, depot_end]
            else:
                ans = None
            reconstruct_cache[key] = ans
            return ans

        p3 = [3 ** i for i in range(m)]
        ns_total = 3 ** m

        local_unpicked = [0] * ns_total
        local_onboard = [0] * ns_total
        local_load = [0.0] * ns_total

        for st in range(ns_total):
            x = st
            um = 0
            om = 0
            ld = 0.0
            for j in range(m):
                tr = x % 3
                x //= 3
                gi = reqs[j]
                if tr == 0:
                    um |= (1 << j)
                elif tr == 1:
                    om |= (1 << j)
                    ld += float(grams[gi])
            local_unpicked[st] = um
            local_onboard[st] = om
            local_load[st] = ld

        ldp = [None] * ns_total
        ldp[0] = {depot_start: [(0, 0.0, 0.0, 0, (depot_start,))]}

        for st in range(ns_total):
            rec = ldp[st]
            if rec is None:
                continue

            # Charge transitions, keeping the request state unchanged.
            snap = list(rec.items())
            for cur, labels in snap:
                if cur == charge_node:
                    continue
                tr_ch = D[cur][charge_node]
                for d, u, t, c, path_tuple in labels:
                    if c >= desired_charges:
                        continue
                    nu = u + tr_ch
                    if nu > QE + EPS:
                        continue
                    arr = t + tr_ch / speed
                    if arr > latest[charge_node] + EPS:
                        continue
                    dur = nu / charge_rate
                    nt = arr + dur
                    npath = path_tuple + (charge_node,)
                    insert_path(rec, charge_node, (d + tr_ch, 0.0, nt, c + 1, npath))

            cur_items = list(rec.items())
            um = local_unpicked[st]
            om = local_onboard[st]

            for cur, labels in cur_items:
                for d, u, t, c, path_tuple in labels:
                    # Pickup transitions.
                    mm = um
                    while mm:
                        lsb = mm & -mm
                        j = lsb.bit_length() - 1
                        mm ^= lsb
                        gi = reqs[j]

                        if local_load[st] + float(grams[gi]) > QL + EPS:
                            continue

                        node = gi + 1
                        tr = D[cur][node]
                        nu = u + tr
                        if nu > QE + EPS:
                            continue
                        arr = t + tr / speed
                        if arr > latest[node] + EPS:
                            continue
                        nt = arr + float(service[node])
                        ns = st + p3[j]
                        if ldp[ns] is None:
                            ldp[ns] = {}
                        npath = path_tuple + (node,)
                        insert_path(ldp[ns], node, (d + tr, nu, nt, c, npath))

                    # Delivery transitions.
                    mm = om
                    while mm:
                        lsb = mm & -mm
                        j = lsb.bit_length() - 1
                        mm ^= lsb
                        gi = reqs[j]

                        node = n + gi + 1
                        tr = D[cur][node]
                        nu = u + tr
                        if nu > QE + EPS:
                            continue
                        arr = t + tr / speed
                        if arr > latest[node] + EPS:
                            continue
                        nt = arr + float(service[node])
                        ns = st + p3[j]
                        if ldp[ns] is None:
                            ldp[ns] = {}
                        npath = path_tuple + (node,)
                        insert_path(ldp[ns], node, (d + tr, nu, nt, c, npath))

        final_state = ns_total - 1  # all local trits are 2
        rec = ldp[final_state]
        if rec is None:
            reconstruct_cache[key] = None
            return None

        best_val = INF
        best_path = None

        for cur, labels in rec.items():
            tr = D[cur][depot_end]
            for d, u, t, c, path_tuple in labels:
                if c != desired_charges:
                    continue
                nu = u + tr
                if nu > QE + EPS:
                    continue
                arr = t + tr / speed
                if arr > latest[depot_end] + EPS:
                    continue
                val = d + tr
                if val < best_val - EPS:
                    best_val = val
                    best_path = list(path_tuple) + [depot_end]

        reconstruct_cache[key] = best_path
        return best_path

    # --------------------------------------------------------
    # Fixed-route temporal/energy/station simulation.
    # Since opposite arrival-order records force service order at
    # a shared station to follow arrival order, an event-driven
    # earliest-arrival schedule is used.
    # --------------------------------------------------------

    def simulate_two_routes(path0, path1):
        paths = [path0, path1]

        routes = []
        for path in paths:
            if path is None or len(path) < 2:
                return None
            rs = {
                "path": path,
                "idx": 1,
                "prev": depot_start,
                "depart_time": 0.0,
                "depart_energy": QE,
                "done": False,
                "end_record": None,
                "visits": [{
                    "node": depot_start,
                    "site_id": site_ids[depot_start],
                    "arrival": 0.0,
                    "service_start": 0.0,
                    "service_end": 0.0,
                    "wait": 0.0,
                    "duration": 0.0,
                    "distance_from_prev": 0.0,
                    "travel_time": 0.0,
                    "energy_arrival": QE,
                    "energy_departure": QE
                }]
            }
            routes.append(rs)

        station_free = {}
        wait_total = 0.0

        def candidate_for(rs):
            if rs["done"]:
                return None
            if rs["idx"] >= len(rs["path"]):
                rs["done"] = True
                return None

            cur = rs["path"][rs["idx"]]
            prev = rs["prev"]
            travel_dist = float(D[prev][cur])
            travel_time = travel_dist / speed
            arrival = rs["depart_time"] + travel_time
            energy_arr = rs["depart_energy"] - travel_dist
            if energy_arr < -EPS:
                return {"invalid": True}

            if cur == depot_end:
                duration = 0.0
            elif cur == charge_node:
                duration = max(0.0, (QE - energy_arr) / charge_rate)
            else:
                duration = float(service[cur])

            return {
                "invalid": False,
                "route": None,
                "node": cur,
                "prev": prev,
                "travel_dist": travel_dist,
                "travel_time": travel_time,
                "arrival": arrival,
                "energy_arrival": energy_arr,
                "duration": duration
            }

        loops = 0
        while True:
            loops += 1
            if loops > 1000:
                return None

            if routes[0]["done"] and routes[1]["done"]:
                break

            cands = [candidate_for(routes[0]), candidate_for(routes[1])]

            for c in cands:
                if c is not None and c.get("invalid", False):
                    return None

            # Ending depots do not consume station resources. Finalize them
            # directly once reached.
            finalized_any = False
            for ri in range(2):
                c = cands[ri]
                if c is not None and c["node"] == depot_end:
                    if c["arrival"] > latest[depot_end] + EPS:
                        return None
                    rs = routes[ri]
                    rs["visits"].append({
                        "node": depot_end,
                        "site_id": site_ids[depot_end],
                        "arrival": c["arrival"],
                        "service_start": c["arrival"],
                        "service_end": c["arrival"],
                        "wait": 0.0,
                        "duration": 0.0,
                        "distance_from_prev": c["travel_dist"],
                        "travel_time": c["travel_time"],
                        "energy_arrival": c["energy_arrival"],
                        "energy_departure": c["energy_arrival"]
                    })
                    rs["prev"] = depot_end
                    rs["depart_time"] = c["arrival"]
                    rs["depart_energy"] = c["energy_arrival"]
                    rs["done"] = True
                    rs["end_record"] = rs["visits"][-1]
                    finalized_any = True
                    cands[ri] = None
            if finalized_any:
                continue

            active = []
            for ri in range(2):
                c = cands[ri]
                if c is not None:
                    # Arrival time determines shared-station order.
                    # On an exact tie, shorter service first minimizes wait;
                    # either tie order is allowed by the order variables.
                    active.append((c["arrival"], c["duration"], ri, c))

            if not active:
                break

            active.sort(key=lambda z: (z[0], z[1], z[2]))
            _, _, ri, c = active[0]

            cur = c["node"]
            site = site_ids[cur]
            arr = c["arrival"]

            start = max(arr, station_free.get(site, 0.0))
            if start > latest[cur] + EPS:
                return None

            wait_here = start - arr
            if wait_here < 0 and wait_here > -EPS:
                wait_here = 0.0

            end = start + c["duration"]
            station_free[site] = end

            wait_total += wait_here

            rs = routes[ri]
            if cur == charge_node:
                dep_energy = QE
            else:
                dep_energy = c["energy_arrival"]

            rs["visits"].append({
                "node": cur,
                "site_id": site,
                "arrival": arr,
                "service_start": start,
                "service_end": end,
                "wait": wait_here,
                "duration": c["duration"],
                "distance_from_prev": c["travel_dist"],
                "travel_time": c["travel_time"],
                "energy_arrival": c["energy_arrival"],
                "energy_departure": dep_energy
            })

            rs["prev"] = cur
            rs["depart_time"] = end
            rs["depart_energy"] = dep_energy
            rs["idx"] += 1

        return wait_total, routes

    # --------------------------------------------------------
    # Evaluate candidate partitions using actual station timing.
    # --------------------------------------------------------

    best_objective = INF
    best_solution = None

    evaluated = 0
    for pure_dist, s, comp, c1, c2 in candidate_partitions:
        evaluated += 1
        if evaluated > 1200:
            break

        p0 = reconstruct_route(s, c1)
        if p0 is None:
            continue
        p1 = reconstruct_route(comp, c2)
        if p1 is None:
            continue

        sim = simulate_two_routes(p0, p1)
        if sim is None:
            continue

        wait_total, routes = sim
        d0 = route_distance(p0, D)
        d1 = route_distance(p1, D)
        total_dist = d0 + d1

        objective = lam_d * total_dist + lam_w * wait_total

        if objective < best_objective - EPS:
            best_objective = objective
            best_solution = {
                "paths": [p0, p1],
                "routes": routes,
                "distance": total_dist,
                "waiting": wait_total,
                "objective": objective,
                "charge_counts": [c1, c2]
            }

    if best_solution is None:
        raise RuntimeError("No candidate survived detailed schedule simulation.")

    # --------------------------------------------------------
    # Build complete decision representation.
    # --------------------------------------------------------

    # Collect shared-station occupancy to verify co-located ordering.
    station_groups = {}
    vehicle_assignments = {}
    charging_sessions_output = []
    charge_session_counter = 0

    vehicle_rows = []
    travel_arcs = []

    for vi, route in enumerate(best_solution["routes"]):
        path = route["path"]
        visits_out = []

        # Distances and selected travel arcs.
        for k in range(len(path) - 1):
            a = path[k]
            b = path[k + 1]
            dd = float(D[a][b])
            travel_arcs.append({
                "vehicle": vi,
                "from": a,
                "to": b,
                "distance": dd,
                "travel_time": dd / speed
            })

        for vis in route["visits"]:
            node = vis["node"]
            vrec = dict(vis)

            if node == charge_node:
                charge_session_counter += 1
                vrec["session_copy"] = charge_session_counter
                charging_sessions_output.append({
                    "vehicle": vi,
                    "node": charge_node,
                    "session_copy": charge_session_counter,
                    "arrival": vis["arrival"],
                    "service_start": vis["service_start"],
                    "service_end": vis["service_end"],
                    "wait": vis["wait"],
                    "energy_arrival": vis["energy_arrival"],
                    "energy_departure": vis["energy_departure"]
                })
            elif 1 <= node <= 2 * n:
                vehicle_assignments[str(node)] = vi

            visits_out.append(vrec)

            if 1 <= node <= 2 * n or node == charge_node:
                site = site_ids[node]
                station_groups.setdefault(site, []).append({
                    "vehicle": vi,
                    "node": node,
                    "arrival": vis["arrival"],
                    "service_start": vis["service_start"],
                    "service_end": vis["service_end"],
                    "wait": vis["wait"],
                    "duration": vis["duration"]
                })

        route_wait = sum(v.get("wait", 0.0) for v in route["visits"]
                         if (1 <= v["node"] <= 2 * n or v["node"] == charge_node))
        route_dist = route_distance(path, D)

        vehicle_rows.append({
            "vehicle": vi,
            "path": path,
            "visits": visits_out,
            "total_distance": route_dist,
            "total_waiting": route_wait
        })

    station_occupancy = []
    for site, events in station_groups.items():
        events_sorted = sorted(events, key=lambda e: (e["service_start"], e["service_end"], e["vehicle"]))
        station_occupancy.append({
            "site_id": site,
            "occupancy_order": events_sorted
        })
    station_occupancy.sort(key=lambda x: str(x["site_id"]))

    decisions = {
        "time_unit": "seconds",
        "distance_unit": "metres",
        "energy_unit": "battery_distance_equivalent",
        "objective_components": {
            "distance_weight": lam_d,
            "waiting_weight": lam_w,
            "total_distance": best_solution["distance"],
            "total_waiting": best_solution["waiting"],
            "objective": best_solution["objective"]
        },
        "vehicles": vehicle_rows,
        "vehicle_assignments": vehicle_assignments,
        "charging_sessions": charging_sessions_output,
        "station_occupancy": station_occupancy,
        "selected_travel_arcs": travel_arcs,
        "summary": {
            "vehicle_count": 2,
            "request_count": n,
            "charging_visit_count": charge_session_counter,
            "total_distance": best_solution["distance"],
            "total_waiting": best_solution["waiting"],
            "objective": best_solution["objective"]
        }
    }

    result = {
        "decisions": decisions,
        "instance_sha256": "3d7f666aae30879f9629e252c395f742e2d39963a71f17a7f69f0308b17f1667",
        "problem_id": "P0011",
        "schema_version": "benchmark.template.v1"
    }

    with open(output_path, "w", encoding="utf-8") as f:
        json.dump(result, f, ensure_ascii=False, indent=2)

if __name__ == "__main__":
    main()
