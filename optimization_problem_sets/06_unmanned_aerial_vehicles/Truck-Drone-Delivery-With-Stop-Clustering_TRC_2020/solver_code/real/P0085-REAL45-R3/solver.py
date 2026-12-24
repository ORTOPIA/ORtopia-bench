import sys
import os
import json
import math
import time
import random
import heapq

PROBLEM_ID = "P0085"
INSTANCE_SHA256 = "86c9ffcb2fa8d99e02501f75aa41dd2bfd650f3f0b1888072c7c5a2ceeb4dd7d"
SCHEMA_VERSION = "benchmark.template.v1"


def main():
    start_time = time.time()
    inst_path = sys.argv[1]
    out_path = sys.argv[2]

    with open(inst_path, "r", encoding="utf-8") as f:
        inst = json.load(f)

    seconds_left = float(os.environ.get("ORTOPIA_SECONDS_LEFT", "3200"))
    if seconds_left <= 30.0:
        total_budget = max(5.0, seconds_left - 3.0)
    else:
        total_budget = max(20.0, min(660.0, seconds_left - 70.0))

    hard_deadline = start_time + total_budget
    first_phase_deadline = start_time + total_budget * 0.44
    second_phase_deadline = start_time + total_budget * 0.84

    random.seed(8500)

    locs = inst["locations"]
    coords = {}
    range_miles = {}
    for row in locs:
        lid = int(row["id"])
        coords[lid] = (float(row["east_100m"]), float(row["north_100m"]))
        r = row.get("one_way_range_miles", None)
        if r is None:
            mass = float(row.get("product_mass_g", 0.0))
            if mass <= 450.0:
                r = 8.0
            elif mass <= 900.0:
                r = 6.0
            else:
                r = 4.0
        range_miles[lid] = float(r)

    ids = sorted(coords.keys())
    depot_id = 0
    cust_ids = [i for i in ids if i != depot_id]
    max_id = max(ids)
    nloc = len(ids)

    coord_unit_m = float(inst.get("coordinate_unit_m", 100.0))
    metres_per_mile = float(inst.get("metres_per_mile", 1609.344))
    miles_per_unit = coord_unit_m / metres_per_mile
    units_per_mile = metres_per_mile / coord_unit_m

    G = int(inst["G"])
    K = int(inst["K"])
    dc = inst["design_cost_USD"]
    fixed_per_drone = float(dc["fixed_per_drone"])
    drone_per_mile = float(dc["drone_per_mile"])
    truck_per_mile = float(dc["truck_per_mile"])

    drone_rate = 2.0 * drone_per_mile * miles_per_unit
    truck_rate = truck_per_mile * miles_per_unit

    euclid = [[0.0] * (max_id + 1) for _ in range(max_id + 1)]
    manh = [[0.0] * (max_id + 1) for _ in range(max_id + 1)]
    for i in ids:
        xi, yi = coords[i]
        for j in ids:
            xj, yj = coords[j]
            dx = xi - xj
            dy = yi - yj
            euclid[i][j] = math.hypot(dx, dy)
            manh[i][j] = abs(dx) + abs(dy)

    range_units = [0.0] * (max_id + 1)
    for i in ids:
        range_units[i] = range_miles[i] * units_per_mile

    elig = [[] for _ in range(max_id + 1)]
    for i in cust_ids:
        lim = range_units[i]
        arr = []
        for j in ids:
            if euclid[i][j] <= lim + 1e-7:
                arr.append(j)
        arr.sort(key=lambda j: euclid[i][j])
        elig[i] = arr

    cover = [[] for _ in range(max_id + 1)]
    for i in cust_ids:
        for j in elig[i]:
            cover[j].append(i)

    sys.setrecursionlimit(10000)

    def objective_value(g, assign_cost_units, truck_distance_units):
        return (
            fixed_per_drone * g
            + drone_rate * assign_cost_units
            + truck_rate * truck_distance_units
        )

    def assignment_heuristic(selected_set, g, strong=False):
        demands = [i for i in cust_ids if i not in selected_set]
        stops = [depot_id] + sorted(selected_set)

        if len(demands) > len(stops) * g:
            return None

        elig_selected = [None] * (max_id + 1)
        for c in demands:
            arr = []
            for j in elig[c]:
                if j == depot_id or j in selected_set:
                    arr.append(j)
            if not arr:
                return None
            elig_selected[c] = arr

        order = sorted(
            demands,
            key=lambda i: (len(elig_selected[i]), range_units[i], i),
        )

        members = [[] for _ in range(max_id + 1)]
        assigned = [-1] * (max_id + 1)
        visited_stop = [0] * (max_id + 1)
        stamp = 0

        def augment(c, st):
            for j in elig_selected[c]:
                if visited_stop[j] == st:
                    continue
                visited_stop[j] = st
                mj = members[j]
                if len(mj) < g:
                    mj.append(c)
                    assigned[c] = j
                    return True
                for idx in range(len(mj)):
                    d = mj[idx]
                    if augment(d, st):
                        mj[idx] = c
                        assigned[c] = j
                        return True
            return False

        for c in order:
            stamp += 1
            if not augment(c, stamp):
                return None

        passes = 2 if strong else 1
        for _ in range(passes):
            for c in demands:
                s = assigned[c]
                if s < 0:
                    continue
                ds = euclid[c][s]
                for t in elig_selected[c]:
                    dt = euclid[c][t]
                    if dt >= ds - 1e-10:
                        break
                    if len(members[t]) < g:
                        members[s].remove(c)
                        members[t].append(c)
                        assigned[c] = t
                        break

            for c in demands:
                s = assigned[c]
                if s < 0:
                    continue
                ds = euclid[c][s]
                swapped = False
                for t in elig_selected[c]:
                    dt = euclid[c][t]
                    if dt >= ds - 1e-10:
                        break
                    if t == s:
                        continue
                    if len(members[t]) >= g:
                        for k in list(members[t]):
                            if k == c:
                                continue
                            if euclid[k][s] <= range_units[k] + 1e-7:
                                old_cost = ds + euclid[k][t]
                                new_cost = dt + euclid[k][s]
                                if new_cost < old_cost - 1e-9:
                                    idx_k = members[t].index(k)
                                    idx_c = members[s].index(c)
                                    members[t][idx_k] = c
                                    members[s][idx_c] = k
                                    assigned[c] = t
                                    assigned[k] = s
                                    swapped = True
                                    break
                    if swapped:
                        break

        total = 0.0
        for c in demands:
            if assigned[c] < 0:
                return None
            total += euclid[c][assigned[c]]

        return total, tuple(assigned)

    assign_cache = {}

    def get_assignment(selected_set, g, strong=False):
        if not isinstance(selected_set, frozenset):
            selected_set = frozenset(selected_set)
        key = (g, selected_set)
        ent = assign_cache.get(key)

        if ent is not None:
            if ent[0] is None:
                return None
            if ent[2] or not strong:
                return ent[0], ent[1]

        res = assignment_heuristic(selected_set, g, strong=strong)

        if res is None:
            if ent is None or ent[0] is None:
                assign_cache[key] = (None, None, True)
                return None
            return ent[0], ent[1]

        new_cost, new_assigned = res
        if ent is not None and ent[0] is not None:
            if ent[0] <= new_cost + 1e-12:
                keep_strong = bool(ent[2] or strong)
                assign_cache[key] = (ent[0], ent[1], keep_strong)
                return ent[0], ent[1]

        assign_cache[key] = (new_cost, new_assigned, bool(strong))
        return new_cost, new_assigned

    def min_cost_assignment(selected_set, g):
        stops = [depot_id] + sorted(selected_set)
        demands = [i for i in cust_ids if i not in selected_set]
        m = len(demands)

        if m > len(stops) * g:
            return None

        source = 0
        cust_base = 1
        stop_base = cust_base + m
        sink = stop_base + len(stops)
        V = sink + 1

        graph = [[] for _ in range(V)]

        def add_edge(u, v, cap, cost):
            fwd = [v, len(graph[v]), cap, float(cost)]
            rev = [u, len(graph[u]), 0, -float(cost)]
            graph[u].append(fwd)
            graph[v].append(rev)
            return len(graph[u]) - 1

        cust_node = {}
        for a, c in enumerate(demands):
            node = cust_base + a
            cust_node[c] = node
            add_edge(source, node, 1, 0.0)

        stop_node = {}
        for b, st in enumerate(stops):
            node = stop_base + b
            stop_node[st] = node
            add_edge(node, sink, g, 0.0)

        cust_edges = {}
        stop_set = set(stops)
        for c in demands:
            u = cust_node[c]
            refs = []
            for st in elig[c]:
                if st in stop_set:
                    idx = add_edge(u, stop_node[st], 1, euclid[c][st])
                    refs.append((idx, st))
            if not refs:
                return None
            cust_edges[c] = refs

        potentials = [0.0] * V
        flow = 0
        INF = 1e100

        while flow < m:
            dist = [INF] * V
            prev_v = [-1] * V
            prev_e = [-1] * V
            dist[source] = 0.0
            heap = [(0.0, source)]

            while heap:
                du, u = heapq.heappop(heap)
                if du > dist[u] + 1e-12:
                    continue
                for ei, e in enumerate(graph[u]):
                    if e[2] <= 0:
                        continue
                    v = e[0]
                    rc = e[3] + potentials[u] - potentials[v]
                    if rc < 0.0 and rc > -1e-8:
                        rc = 0.0
                    nd = du + rc
                    if nd < dist[v] - 1e-12:
                        dist[v] = nd
                        prev_v[v] = u
                        prev_e[v] = ei
                        heapq.heappush(heap, (nd, v))

            if dist[sink] >= INF / 2:
                return None

            for v in range(V):
                if dist[v] < INF / 2:
                    potentials[v] += dist[v]

            v = sink
            while v != source:
                u = prev_v[v]
                ei = prev_e[v]
                if u < 0 or ei < 0:
                    return None
                e = graph[u][ei]
                e[2] -= 1
                graph[v][e[1]][2] += 1
                v = u
            flow += 1

        assigned_map = {}
        total_cost = 0.0
        for c in demands:
            u = cust_node[c]
            chosen = None
            for idx, st in cust_edges[c]:
                if graph[u][idx][2] == 0:
                    chosen = st
                    break
            if chosen is None:
                return None
            assigned_map[c] = chosen
            total_cost += euclid[c][chosen]

        return total_cost, assigned_map

    def tour_length(tour):
        total = 0.0
        for i in range(len(tour) - 1):
            total += manh[tour[i]][tour[i + 1]]
        return total

    def two_opt(tour):
        t = list(tour)
        unchanged = False
        guard = 0
        while not unchanged and guard < 300:
            guard += 1
            unchanged = True
            m = len(t)
            if m <= 3:
                break
            for i in range(1, m - 2):
                a = t[i - 1]
                b = t[i]
                ab = manh[a][b]
                for j in range(i + 1, m - 1):
                    c = t[j]
                    d = t[j + 1]
                    old = ab + manh[c][d]
                    new = manh[a][c] + manh[b][d]
                    if new < old - 1e-9:
                        t[i:j + 1] = reversed(t[i:j + 1])
                        unchanged = False
                        break
                if not unchanged:
                    break
        return t

    def or_opt_best(tour):
        t = list(tour)
        m = len(t)
        if m <= 3:
            return t, False

        best_delta = 0.0
        best_move = None

        for seg_len in (1, 2, 3):
            if seg_len > m - 3:
                continue
            for i in range(1, m - seg_len):
                seg = t[i:i + seg_len]
                prev_node = t[i - 1]
                next_node = t[i + seg_len]
                rem_delta = (
                    manh[prev_node][next_node]
                    - manh[prev_node][seg[0]]
                    - manh[seg[-1]][next_node]
                )
                u = t[:i] + t[i + seg_len:]

                for p in range(len(u) - 1):
                    x = u[p]
                    y = u[p + 1]
                    base_ins = -manh[x][y]

                    ins1 = manh[x][seg[0]] + manh[seg[-1]][y] + base_ins
                    d1 = rem_delta + ins1
                    if d1 < best_delta - 1e-9:
                        best_delta = d1
                        best_move = (i, seg_len, p, False)

                    if seg_len > 1:
                        ins2 = manh[x][seg[-1]] + manh[seg[0]][y] + base_ins
                        d2 = rem_delta + ins2
                        if d2 < best_delta - 1e-9:
                            best_delta = d2
                            best_move = (i, seg_len, p, True)

        if best_move is None:
            return t, False

        i, seg_len, p, rev = best_move
        seg = t[i:i + seg_len]
        u = t[:i] + t[i + seg_len:]
        if rev:
            seg = list(reversed(seg))
        new_t = u[:p + 1] + seg + u[p + 1:]
        return new_t, True

    def swap_nodes_best(tour):
        t = list(tour)
        m = len(t)
        if m <= 4:
            return t, False
        baseline = tour_length(t)
        best_len = baseline
        best_t = None
        for i in range(1, m - 2):
            for j in range(i + 1, m - 1):
                cand = list(t)
                cand[i], cand[j] = cand[j], cand[i]
                cl = tour_length(cand)
                if cl < best_len - 1e-9:
                    best_len = cl
                    best_t = cand
        if best_t is None:
            return t, False
        return best_t, True

    def basic_optimize_tour(tour):
        t = list(tour)
        for _ in range(30):
            t = two_opt(t)
            t, changed = or_opt_best(t)
            if not changed:
                break
        return two_opt(t)

    def strong_optimize_tour(tour):
        t = basic_optimize_tour(tour)
        for _ in range(25):
            t = basic_optimize_tour(t)
            t2, changed = swap_nodes_best(t)
            if not changed:
                break
            t = basic_optimize_tour(t2)
        return basic_optimize_tour(t)

    def nearest_tour(selected_set, rng=None, randomized=False):
        unvisited = sorted(selected_set)
        t = [depot_id]
        cur = depot_id
        while unvisited:
            unvisited.sort(key=lambda x: manh[cur][x])
            if randomized and len(unvisited) > 1 and rng is not None:
                lim = min(3, len(unvisited))
                pick = rng.randrange(lim)
            else:
                pick = 0
            nxt = unvisited.pop(pick)
            t.append(nxt)
            cur = nxt
        t.append(depot_id)
        return t

    def best_insertion(tour, node):
        best = float("inf")
        best_pos = 0
        for pos in range(len(tour) - 1):
            a = tour[pos]
            b = tour[pos + 1]
            inc = manh[a][node] + manh[node][b] - manh[a][b]
            if inc < best:
                best = inc
                best_pos = pos
        return best, best_pos

    def build_tour_for_set(selected_set, hint=None):
        if hint is not None and len(hint) >= 2:
            interior = []
            present = set()
            for x in hint[1:-1]:
                if x in selected_set and x not in present:
                    interior.append(x)
                    present.add(x)
            t = [depot_id] + interior + [depot_id]
            missing = [x for x in sorted(selected_set) if x not in present]
            for q in missing:
                _, pos = best_insertion(t, q)
                t.insert(pos + 1, q)
            return basic_optimize_tour(t)
        return basic_optimize_tour(nearest_tour(selected_set))

    def full_tsp_polish(selected_set, hint, deadline):
        nodes = sorted(selected_set)
        if not nodes:
            return [depot_id, depot_id]

        rng = random.Random(191 + len(nodes) * 17)
        base = strong_optimize_tour(build_tour_for_set(selected_set, hint))
        best_t = base
        best_len = tour_length(base)

        nearest = basic_optimize_tour(nearest_tour(selected_set))
        nl = tour_length(nearest)
        if nl < best_len - 1e-9:
            best_t, best_len = nearest, nl

        for _ in range(18):
            if time.time() >= deadline:
                break
            t = nearest_tour(selected_set, rng, randomized=True)
            t = strong_optimize_tour(t)
            tl = tour_length(t)
            if tl < best_len - 1e-9:
                best_t, best_len = t, tl

        for it in range(220):
            if time.time() >= deadline:
                break
            interior = list(best_t[1:-1])
            if len(interior) >= 8:
                cuts = sorted(rng.sample(range(1, len(interior)), 3))
                a, b, c = cuts
                arr = interior[:a] + interior[b:c] + interior[a:b] + interior[c:]
            elif len(interior) >= 4:
                arr = list(interior)
                swaps = 1 + rng.randrange(2)
                for _ in range(swaps):
                    x, y = rng.sample(range(len(arr)), 2)
                    arr[x], arr[y] = arr[y], arr[x]
            else:
                arr = list(interior)
                rng.shuffle(arr)

            cand = [depot_id] + arr + [depot_id]
            cand = basic_optimize_tour(cand)
            cl = tour_length(cand)

            if cl < best_len + 1e-9:
                cand2 = strong_optimize_tour(cand)
                cl2 = tour_length(cand2)
                if cl2 < best_len - 1e-9:
                    best_t, best_len = cand2, cl2

        best_t = strong_optimize_tour(best_t)
        return best_t

    def build_initial_selected(count):
        selected = set()
        nearest = [euclid[i][depot_id] for i in range(max_id + 1)]
        covered = [False] * (max_id + 1)

        for i in cust_ids:
            if euclid[i][depot_id] <= range_units[i] + 1e-7:
                covered[i] = True

        while len(selected) < count:
            best_s = None
            best_score = -1e100
            for s in cust_ids:
                if s in selected:
                    continue
                gain = 0
                for i in cover[s]:
                    if not covered[i]:
                        gain += 1
                reduction = 0.0
                for i in cust_ids:
                    d = euclid[i][s]
                    if d < nearest[i]:
                        reduction += nearest[i] - d
                score = gain * 1.0e7 + reduction
                if score > best_score + 1e-12:
                    best_score = score
                    best_s = s

            if best_s is None:
                break

            selected.add(best_s)
            for i in cust_ids:
                d = euclid[i][best_s]
                if d < nearest[i]:
                    nearest[i] = d
                if d <= range_units[i] + 1e-7:
                    covered[i] = True

        return frozenset(selected)

    max_customer_stops = min(len(cust_ids), K - 1)

    def make_state(selected_set, g, tour_hint=None, strong=False):
        if not isinstance(selected_set, frozenset):
            selected_set = frozenset(selected_set)
        if len(selected_set) > max_customer_stops:
            return None
        rr = get_assignment(selected_set, g, strong=strong)
        if rr is None:
            return None
        assign_cost, assigned = rr
        tour = build_tour_for_set(selected_set, tour_hint)
        L = tour_length(tour)
        obj = objective_value(g, assign_cost, L)
        return {
            "selected": selected_set,
            "tour": tour,
            "L": L,
            "assign_cost": assign_cost,
            "assigned": assigned,
            "obj": obj,
            "g": g,
        }

    def local_loop(current, g, deadline):
        while time.time() < deadline:
            rr = get_assignment(current["selected"], g, strong=True)
            if rr is not None and rr[0] < current["assign_cost"] - 1e-10:
                current["assign_cost"] = rr[0]
                current["assigned"] = rr[1]
                current["obj"] = objective_value(
                    g, current["assign_cost"], current["L"]
                )

            cur_obj = current["obj"]
            cur_tour = current["tour"]
            cur_sel = current["selected"]
            cur_L = current["L"]

            # Best single removal, with its tour locally reoptimized.
            best_rem = None
            for p in list(cur_sel):
                if time.time() >= deadline:
                    break
                new_sel = frozenset(x for x in cur_sel if x != p)
                rr2 = get_assignment(new_sel, g, strong=False)
                if rr2 is None:
                    continue
                u = [x for x in cur_tour if x != p]
                u = basic_optimize_tour(u)
                L2 = tour_length(u)
                obj2 = objective_value(g, rr2[0], L2)
                if obj2 < cur_obj - 1e-8:
                    if best_rem is None or obj2 < best_rem[0]:
                        best_rem = (obj2, new_sel, u, L2, rr2[0], rr2[1])

            if best_rem is not None:
                obj2, new_sel, u, L2, ac, aa = best_rem
                current = {
                    "selected": new_sel,
                    "tour": u,
                    "L": L2,
                    "assign_cost": ac,
                    "assigned": aa,
                    "obj": obj2,
                    "g": g,
                }
                continue

            if time.time() >= deadline:
                break

            route_margin = max(0.30, 0.035 * truck_rate * max(cur_L, 1.0))

            # Best single addition.
            if len(cur_sel) < max_customer_stops:
                add_cands = []
                unselected = [q for q in cust_ids if q not in cur_sel]

                for q in unselected:
                    if time.time() >= deadline:
                        break
                    inc, pos = best_insertion(cur_tour, q)
                    route_est = cur_L + inc
                    lower = fixed_per_drone * g + truck_rate * route_est
                    if lower >= cur_obj + route_margin:
                        continue

                    new_sel = frozenset(set(cur_sel) | {q})
                    rr2 = get_assignment(new_sel, g, strong=False)
                    if rr2 is None:
                        continue

                    est = (
                        fixed_per_drone * g
                        + truck_rate * route_est
                        + drone_rate * rr2[0]
                    )
                    if est < cur_obj + route_margin:
                        add_cands.append((est, q, pos, rr2[0], rr2[1]))

                add_cands.sort(key=lambda x: x[0])
                best_add = None
                for est, q, pos, ac, aa in add_cands[:6]:
                    t2 = cur_tour[:pos + 1] + [q] + cur_tour[pos + 1:]
                    t2 = basic_optimize_tour(t2)
                    L2 = tour_length(t2)
                    obj2 = objective_value(g, ac, L2)
                    if obj2 < cur_obj - 1e-8:
                        if best_add is None or obj2 < best_add[0]:
                            best_add = (
                                obj2,
                                frozenset(set(cur_sel) | {q}),
                                t2,
                                L2,
                                ac,
                                aa,
                            )

                if best_add is not None:
                    obj2, new_sel, t2, L2, ac, aa = best_add
                    current = {
                        "selected": new_sel,
                        "tour": t2,
                        "L": L2,
                        "assign_cost": ac,
                        "assigned": aa,
                        "obj": obj2,
                        "g": g,
                    }
                    continue

            if time.time() >= deadline:
                break

            # Single-stop exchange (replace one selected stop by an unselected one).
            unselected = [q for q in cust_ids if q not in cur_sel]
            assigned_cur = current["assigned"]
            swap_cands = []

            p_list = list(cur_sel)
            for p in p_list:
                if time.time() >= deadline:
                    break

                u = [x for x in cur_tour if x != p]
                L0 = tour_length(u)
                pc = []

                for q in unselected:
                    if time.time() >= deadline:
                        break
                    inc, pos = best_insertion(u, q)
                    route_est = L0 + inc
                    assigned_stop = assigned_cur[q]
                    if assigned_stop < 0:
                        own_d = euclid[q][depot_id]
                    else:
                        own_d = euclid[q][assigned_stop]
                    score = truck_rate * route_est - drone_rate * own_d
                    pc.append((score, q, pos, route_est))

                if not pc:
                    continue

                pc.sort(key=lambda x: x[0])
                chosen = {}

                for item in pc[:18]:
                    chosen[item[1]] = item
                for item in sorted(pc, key=lambda z: euclid[p][z[1]])[:4]:
                    chosen[item[1]] = item
                if len(pc) > 22:
                    for _ in range(3):
                        item = pc[random.randrange(len(pc))]
                        chosen[item[1]] = item

                for _, q, pos, route_est in chosen.values():
                    if time.time() >= deadline:
                        break
                    lower = fixed_per_drone * g + truck_rate * route_est
                    if lower >= cur_obj + route_margin:
                        continue

                    new_sel = frozenset((set(cur_sel) - {p}) | {q})
                    rr2 = get_assignment(new_sel, g, strong=False)
                    if rr2 is None:
                        continue

                    est = (
                        fixed_per_drone * g
                        + truck_rate * route_est
                        + drone_rate * rr2[0]
                    )
                    if est < cur_obj + route_margin:
                        swap_cands.append(
                            (est, p, q, pos, rr2[0], rr2[1])
                        )

            if time.time() >= deadline:
                break

            swap_cands.sort(key=lambda x: x[0])
            best_swap = None

            for est, p, q, pos, ac, aa in swap_cands[:7]:
                if time.time() >= deadline:
                    break
                u = [x for x in cur_tour if x != p]
                t2 = u[:pos + 1] + [q] + u[pos + 1:]
                t2 = basic_optimize_tour(t2)
                L2 = tour_length(t2)
                obj2 = objective_value(g, ac, L2)
                if obj2 < cur_obj - 1e-8:
                    if best_swap is None or obj2 < best_swap[0]:
                        new_sel = frozenset((set(cur_sel) - {p}) | {q})
                        best_swap = (obj2, new_sel, t2, L2, ac, aa)

            if best_swap is not None:
                obj2, new_sel, t2, L2, ac, aa = best_swap
                current = {
                    "selected": new_sel,
                    "tour": t2,
                    "L": L2,
                    "assign_cost": ac,
                    "assigned": aa,
                    "obj": obj2,
                    "g": g,
                }
                continue

            break

        return current

    def perturb_state(base, g, rng):
        for _attempt in range(7):
            cur_sel = set(base["selected"])
            if not cur_sel:
                return None

            large = rng.random() < 0.27
            if large:
                r = rng.randint(4, min(7, len(cur_sel)))
            else:
                r = rng.randint(1, min(3, len(cur_sel)))

            removed = rng.sample(list(cur_sel), r)
            for x in removed:
                cur_sel.discard(x)

            base_size = len(base["selected"])
            delta = rng.choice([-1, 0, 0, 1]) if large else rng.choice([-1, 0, 0, 0, 1])
            target_size = base_size + delta
            target_size = max(1, min(max_customer_stops, target_size))
            add_count = max(0, target_size - len(cur_sel))

            unselected = [q for q in cust_ids if q not in cur_sel]
            if add_count > len(unselected):
                add_count = len(unselected)
            if add_count < 0:
                add_count = 0

            mode = rng.randrange(3)
            chosen = []

            if add_count > 0:
                if mode == 0:
                    chosen = rng.sample(unselected, add_count)
                elif mode == 1:
                    assigned = base["assigned"]
                    scored = []
                    for q in unselected:
                        s = assigned[q]
                        d = euclid[q][s] if s >= 0 else euclid[q][depot_id]
                        scored.append((d + rng.random() * 8.0, q))
                    scored.sort(reverse=True)
                    chosen = [q for _, q in scored[:add_count]]
                else:
                    if removed:
                        scored = []
                        for q in unselected:
                            md = min(manh[q][x] for x in removed)
                            scored.append((md + rng.random() * 20.0, q))
                        scored.sort()
                        chosen = [q for _, q in scored[:add_count]]
                    else:
                        chosen = rng.sample(unselected, add_count)

            for q in chosen:
                cur_sel.add(q)

            if not cur_sel or len(cur_sel) > max_customer_stops:
                continue

            new_fs = frozenset(cur_sel)
            rr = get_assignment(new_fs, g, strong=False)
            if rr is None:
                continue

            tour = build_tour_for_set(new_fs, base["tour"])
            L = tour_length(tour)
            obj = objective_value(g, rr[0], L)
            return {
                "selected": new_fs,
                "tour": tour,
                "L": L,
                "assign_cost": rr[0],
                "assigned": rr[1],
                "obj": obj,
                "g": g,
            }

        return None

    def record_top(top_list, st):
        key = st["selected"]
        for idx, old in enumerate(top_list):
            if old["selected"] == key:
                if st["obj"] < old["obj"] - 1e-9:
                    top_list[idx] = st
                break
        else:
            top_list.append(st)
        top_list.sort(key=lambda s: s["obj"])
        del top_list[5:]

    def solve_for_g(g, deadline, initial_selected):
        rng = random.Random(9000 + g * 131)
        st = make_state(initial_selected, g, None, strong=False)

        if st is None:
            best_try = None
            for _ in range(60):
                ksel = min(max_customer_stops, max(1, len(cust_ids) // 4 + 1))
                cand = frozenset(rng.sample(cust_ids, ksel))
                st2 = make_state(cand, g, None, strong=False)
                if st2 is not None:
                    if best_try is None or st2["obj"] < best_try["obj"]:
                        best_try = st2
            st = best_try

        if st is None:
            return []

        st = local_loop(st, g, deadline)
        tops = []
        record_top(tops, st)

        best = st
        current = st
        it = 0

        while time.time() < deadline:
            it += 1
            base = best if (it % 3 != 0) else current
            kicked = perturb_state(base, g, rng)
            if kicked is None:
                if time.time() >= deadline:
                    break
                continue

            cand = local_loop(kicked, g, deadline)
            if cand is None:
                continue

            record_top(tops, cand)

            if cand["obj"] < best["obj"] - 1e-9:
                best = cand

            if cand["obj"] < current["obj"] + 2.0 or (it % 5 == 0):
                current = cand
            else:
                current = best

        return tops

    # Determine feasible drone counts.
    feasible_gs = []
    max_s = max_customer_stops
    min_demands = len(cust_ids) - max_s
    for gg in range(1, G + 1):
        if min_demands <= (max_s + 1) * gg:
            feasible_gs.append(gg)
    feasible_gs.sort(reverse=True)
    if not feasible_gs:
        feasible_gs = [max(1, G)]

    initial_selected = build_initial_selected(max_customer_stops)

    phase_deadlines = []
    if len(feasible_gs) == 1:
        phase_deadlines = [max(start_time, hard_deadline - 0.16 * total_budget)]
    else:
        for idx, _ in enumerate(feasible_gs):
            if idx == 0:
                phase_deadlines.append(first_phase_deadline)
            elif idx == len(feasible_gs) - 1:
                phase_deadlines.append(second_phase_deadline)
            else:
                frac = 0.44 + (0.40 * idx / max(1, len(feasible_gs) - 1))
                phase_deadlines.append(start_time + total_budget * frac)

    all_tops = []
    for gg, dl in zip(feasible_gs, phase_deadlines):
        tops = solve_for_g(gg, min(dl, hard_deadline - 5.0), initial_selected)
        for st in tops:
            all_tops.append(st)

    if not all_tops:
        for gg in feasible_gs:
            st = make_state(initial_selected, gg, None, strong=False)
            if st is not None:
                all_tops.append(st)
                break

    if not all_tops:
        raise RuntimeError("Failed to construct a feasible solution")

    all_tops.sort(key=lambda s: s["obj"])
    final_candidates = all_tops[:10]

    best_final = None
    total_candidates = len(final_candidates)

    for idx, st in enumerate(final_candidates):
        now = time.time()
        remain = max(1.0, hard_deadline - now - 3.0)
        nleft = max(1, total_candidates - idx)
        tsp_budget = max(1.0, min(10.0, remain / nleft))
        tsp_deadline = min(hard_deadline - 2.0, now + tsp_budget)

        gg = st["g"]
        selected = st["selected"]

        exact = min_cost_assignment(selected, gg)
        if exact is None:
            rr = get_assignment(selected, gg, strong=True)
            if rr is None:
                continue
            exact_cost = rr[0]
            assigned_map = {
                c: rr[1][c]
                for c in cust_ids
                if c not in selected and rr[1][c] >= 0
            }
        else:
            exact_cost, assigned_map = exact

        final_tour = full_tsp_polish(
            selected,
            st["tour"],
            tsp_deadline,
        )
        final_L = tour_length(final_tour)
        final_obj = objective_value(gg, exact_cost, final_L)

        if best_final is None or final_obj < best_final["objective"] - 1e-9:
            best_final = {
                "g": gg,
                "selected": selected,
                "tour": final_tour,
                "assigned_map": assigned_map,
                "assign_cost": exact_cost,
                "truck_distance": final_L,
                "objective": final_obj,
            }

    if best_final is None:
        raise RuntimeError("Failed to finalize a feasible solution")

    g_best = int(best_final["g"])
    selected_best = best_final["selected"]
    tour_best = best_final["tour"]
    assigned_map = best_final["assigned_map"]

    assigned_focal = [0] * (max_id + 1)
    assigned_focal[depot_id] = depot_id
    for s in selected_best:
        assigned_focal[s] = s
    for c, s in assigned_map.items():
        assigned_focal[c] = s

    cust_index = {c: idx for idx, c in enumerate(cust_ids)}
    nondepot_order = [1] * len(cust_ids)

    interior = tour_best[1:-1]
    for pos, stop in enumerate(interior, start=1):
        if stop in cust_index:
            nondepot_order[cust_index[stop]] = pos

    output = {
        "problem_id": PROBLEM_ID,
        "schema_version": SCHEMA_VERSION,
        "instance_sha256": INSTANCE_SHA256,
        "decisions": {
            "drone_count": g_best,
            "truck_tour": tour_best,
            "assigned_focal_point": assigned_focal,
            "nondepot_order": nondepot_order,
        },
        "decision_representation": {
            "assigned_focal_point": "list indexed by location id 0..max_id; value is the chosen focal-point location id, including the depot",
            "nondepot_order": "list indexed by non-depot locations in ascending id order; values are MTZ integer order variables",
            "cost_unit": "USD",
            "distance_unit": "coordinates from locations rows (100 m)",
            "truck_tour": "location ids, starts and ends at depot id 0",
        },
        "objective": float(best_final["objective"]),
    }

    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(output, f, ensure_ascii=False, indent=2)


if __name__ == "__main__":
    main()
