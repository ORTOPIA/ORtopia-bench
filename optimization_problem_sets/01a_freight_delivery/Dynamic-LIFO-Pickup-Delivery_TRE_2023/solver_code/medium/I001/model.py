import bisect
import heapq
import math
from collections import defaultdict

INSTANCE_SHA256 = "5c2eae2203a53bb69f121a8b1f785c207bffff6f91df58e1c0a39aa8650ce45d"


def _get_model_data(data):
    if isinstance(data, dict) and "model_data" in data:
        return data["model_data"]
    return data


def _ceil_div(r, delta):
    if isinstance(r, int) and isinstance(delta, int):
        if r <= 0:
            return 0
        return (r + delta - 1) // delta
    if r <= 0:
        return 0
    c = int(math.ceil((r / delta) - 1e-12))
    while c * delta < r - 1e-12:
        c += 1
    return max(0, c)


def _find_dock_slot(intervals, earliest_start, dur):
    t = earliest_start
    for s, e in intervals:
        if e <= t:
            continue
        if t + dur <= s:
            return t
        t = e
    return t


def _choose_earliest_dock(dock_cals, earliest_start, dur):
    best_j = -1
    best_t = None
    for j, cal in enumerate(dock_cals):
        if not cal or cal[-1][1] <= earliest_start:
            return j, earliest_start
    for j, cal in enumerate(dock_cals):
        t = _find_dock_slot(cal, earliest_start, dur)
        if best_t is None or t < best_t:
            best_t = t
            best_j = j
            if best_t == earliest_start:
                break
    return best_j, best_t


class _Trip:
    __slots__ = (
        "visits",
        "durs",
        "travel_dist",
        "travel_time",
        "est_dur",
        "orders",
        "qty_sum",
        "peak_qty",
        "kind",
        "od",
        "p_loc",
        "end_loc",
        "min_deadline",
        "num_parents",
        "bottleneck_dur",
        "handling_sum",
    )

    def __init__(
        self,
        visits,
        durs,
        travel_dist,
        travel_time,
        orders,
        qty_sum,
        peak_qty,
        kind,
        od,
        min_deadline,
        num_parents,
        handling_sum,
    ):
        self.visits = visits
        self.durs = durs
        self.travel_dist = travel_dist
        self.travel_time = travel_time
        self.est_dur = sum(durs) + travel_time
        self.orders = orders
        self.qty_sum = qty_sum
        self.peak_qty = peak_qty
        self.kind = kind
        self.od = od
        self.p_loc = visits[0][0]
        self.end_loc = visits[-1][0]
        self.min_deadline = min_deadline
        self.num_parents = num_parents
        self.bottleneck_dur = max(durs) if durs else 1
        self.handling_sum = handling_sum


def _make_direct_trip(oids, p, d, order_map, parent_dl, gate, dist, tau):
    oids_t = tuple(oids)
    qty_sum = 0
    pick_sec_sum = 0
    drop_sec_sum = 0
    min_dl = None
    parents = set()
    for oid in oids_t:
        o = order_map[oid]
        qty_sum += o["quantity"]
        pick_sec_sum += o["load_seconds"]
        drop_sec_sum += o["unload_seconds"]
        pid = o["parent_id"]
        parents.add(pid)
        dl = parent_dl[pid]
        if min_dl is None or dl < min_dl:
            min_dl = dl

    if p != d:
        ev0 = tuple(("pickup", oid) for oid in oids_t)
        ev1 = tuple(("delivery", oid) for oid in reversed(oids_t))
        visits = ((p, ev0), (d, ev1))
        durs = (gate + pick_sec_sum, gate + drop_sec_sum)
        t_dist = dist[p][d]
        t_time = tau[p][d]
        peak_qty = qty_sum
    else:
        ev0 = tuple(ev for oid in oids_t for ev in (("pickup", oid), ("delivery", oid)))
        visits = ((p, ev0),)
        durs = (gate + pick_sec_sum + drop_sec_sum,)
        t_dist = 0
        t_time = 0
        peak_qty = max(order_map[oid]["quantity"] for oid in oids_t) if oids_t else 0

    return _Trip(
        visits=visits,
        durs=durs,
        travel_dist=t_dist,
        travel_time=t_time,
        orders=oids_t,
        qty_sum=qty_sum,
        peak_qty=peak_qty,
        kind="direct",
        od=(p, d),
        min_deadline=min_dl,
        num_parents=len(parents),
        handling_sum=pick_sec_sum + drop_sec_sum,
    )


def _make_multi_trip(visits, order_map, parent_dl, gate, dist, tau, max_cap):
    stack = []
    cur_qty = 0
    peak_qty = 0
    picked = set()
    delivered = set()
    durs = []
    oids = []
    qty_sum = 0
    handling_sum = 0
    parents = set()
    min_dl = None
    seen_locs = set()

    for loc, evs in visits:
        if not evs or loc in seen_locs:
            return None
        seen_locs.add(loc)
        dur = gate
        for etype, oid in evs:
            o = order_map[oid]
            if etype == "pickup":
                if o["pickup"] != loc or oid in picked:
                    return None
                stack.append(oid)
                picked.add(oid)
                q = o["quantity"]
                cur_qty += q
                if cur_qty > max_cap:
                    return None
                if cur_qty > peak_qty:
                    peak_qty = cur_qty
                dur += o["load_seconds"]
                oids.append(oid)
                qty_sum += q
                handling_sum += o["load_seconds"] + o["unload_seconds"]
                pid = o["parent_id"]
                parents.add(pid)
                dl = parent_dl[pid]
                if min_dl is None or dl < min_dl:
                    min_dl = dl
            else:
                if o["delivery"] != loc or not stack or stack[-1] != oid:
                    return None
                stack.pop()
                delivered.add(oid)
                cur_qty -= o["quantity"]
                dur += o["unload_seconds"]
        durs.append(dur)

    if stack or picked != delivered or cur_qty != 0:
        return None

    t_dist = 0
    t_time = 0
    for i in range(len(visits) - 1):
        f1 = visits[i][0]
        f2 = visits[i + 1][0]
        t_dist += dist[f1][f2]
        t_time += tau[f1][f2]

    return _Trip(
        visits=tuple((loc, tuple(evs)) for loc, evs in visits),
        durs=tuple(durs),
        travel_dist=t_dist,
        travel_time=t_time,
        orders=tuple(oids),
        qty_sum=qty_sum,
        peak_qty=peak_qty,
        kind="multi",
        od=None,
        min_deadline=min_dl,
        num_parents=len(parents),
        handling_sum=handling_sum,
    )


def _sort_trips(trips, T_h, mode="atc", kappa=30.0):
    if len(trips) <= 1:
        return list(trips)
    if mode == "edd":
        return sorted(trips, key=lambda t: (t.min_deadline, t.est_dur))
    if mode == "slack":
        return sorted(trips, key=lambda t: (t.min_deadline - (T_h + t.est_dur), t.bottleneck_dur))
    if mode == "wspt":
        return sorted(
            trips,
            key=lambda t: (
                0 if t.min_deadline <= T_h + t.est_dur else 1,
                -(t.num_parents / max(1.0, t.bottleneck_dur)),
                t.min_deadline,
            ),
        )

    def atc_key(t):
        slack = t.min_deadline - (T_h + t.est_dur)
        w_over_p = t.num_parents / max(1.0, t.bottleneck_dur)
        if slack <= 0:
            score = w_over_p
        else:
            val = -slack / kappa
            score = w_over_p * (math.exp(val) if val > -50.0 else 0.0)
        return (-score, t.min_deadline, t.bottleneck_dur)

    return sorted(trips, key=atc_key)


def _evaluate_epoch(
    trips,
    T_h,
    base_heaps,
    base_docks,
    committed_parent_C,
    order_parent,
    parent_dl,
    dist,
    tau,
    lam,
    num_vehicles,
    capacities_sorted,
    record_details=False,
):
    heaps = {k: list(v) for k, v in base_heaps.items()}
    docks = {f: [list(cal) for cal in cals] for f, cals in base_docks.items()}

    epoch_parent_C = {}
    total_dist = 0
    inv_k = 1.0 / num_vehicles
    lam_over_3600 = lam / 3600.0

    details = [] if record_details else None
    trip_waits = [False] * len(trips) if record_details else None
    trip_tardy = [False] * len(trips) if record_details else None
    congested_factories = set() if record_details else None
    any_wait = False

    for t_idx, trip in enumerate(trips):
        p0 = trip.p_loc
        req_cap = trip.peak_qty
        visits = trip.visits
        durs = trip.durs
        n_v = len(visits)

        chosen_key = None
        if dist[p0][p0] == 0:
            for cap in capacities_sorted:
                if cap < req_cap:
                    continue
                key = (p0, cap)
                h_list = heaps.get(key)
                if h_list and h_list[0][0] + tau[p0][p0] <= T_h:
                    chosen_key = key
                    break

        best_plan = None
        if chosen_key is not None:
            avail_t, vid = heaps[chosen_key][0]
            dh_dist = dist[p0][p0]
            A0 = avail_t + tau[p0][p0]
            cur_min_s = A0 if A0 > T_h else T_h
            plan_visits = []
            prev_E = 0
            for i in range(n_v):
                loc_i, evs_i = visits[i]
                dur_i = durs[i]
                if i == 0:
                    arr_i = A0
                    es_i = cur_min_s
                else:
                    prev_loc = visits[i - 1][0]
                    arr_i = prev_E + tau[prev_loc][loc_i]
                    es_i = arr_i if arr_i > T_h else T_h
                j_i, S_i = _choose_earliest_dock(docks[loc_i], es_i, dur_i)
                E_i = S_i + dur_i
                plan_visits.append((loc_i, j_i, arr_i, S_i, E_i, evs_i, es_i))
                prev_E = E_i
            best_plan = (chosen_key, dh_dist, plan_visits)
        else:
            best_score = None
            for key, h_list in heaps.items():
                if not h_list:
                    continue
                f_cur, cap = key
                if cap < req_cap:
                    continue
                avail_t, vid = h_list[0]
                dh_dist = dist[f_cur][p0]
                A0 = avail_t + tau[f_cur][p0]
                cur_min_s = A0 if A0 > T_h else T_h
                plan_visits = []
                cand_parent_C = {}
                prev_E = 0
                for i in range(n_v):
                    loc_i, evs_i = visits[i]
                    dur_i = durs[i]
                    if i == 0:
                        arr_i = A0
                        es_i = cur_min_s
                    else:
                        prev_loc = visits[i - 1][0]
                        arr_i = prev_E + tau[prev_loc][loc_i]
                        es_i = arr_i if arr_i > T_h else T_h
                    j_i, S_i = _choose_earliest_dock(docks[loc_i], es_i, dur_i)
                    E_i = S_i + dur_i
                    plan_visits.append((loc_i, j_i, arr_i, S_i, E_i, evs_i, es_i))
                    for etype, oid in evs_i:
                        if etype == "delivery":
                            pid = order_parent[oid]
                            prev_c = cand_parent_C.get(pid)
                            if prev_c is None or E_i > prev_c:
                                cand_parent_C[pid] = E_i
                    prev_E = E_i

                inc_tard = 0.0
                for pid, c_val in cand_parent_C.items():
                    base_c = epoch_parent_C.get(pid, committed_parent_C.get(pid, -1e18))
                    dl = parent_dl[pid]
                    old_lat = base_c - dl
                    if old_lat < 0.0:
                        old_lat = 0.0
                    new_c = c_val if c_val > base_c else base_c
                    new_lat = new_c - dl
                    if new_lat < 0.0:
                        new_lat = 0.0
                    if new_lat > old_lat:
                        inc_tard += (new_lat - old_lat) * lam_over_3600

                cand_cost = inc_tard + (dh_dist + trip.travel_dist) * inv_k
                score = (cand_cost, -len(h_list), cap)
                if best_score is None or score < best_score:
                    best_score = score
                    best_plan = (key, dh_dist, plan_visits)

        if best_plan is None:
            return 1e18, None

        win_key, dh_dist, plan_visits = best_plan
        _, cap_win = win_key
        _, vid = heapq.heappop(heaps[win_key])
        total_dist += dh_dist + trip.travel_dist

        had_wait = False
        had_tardy = False
        for loc_i, j_i, arr_i, S_i, E_i, evs_i, es_i in plan_visits:
            if S_i > es_i or arr_i > T_h:
                had_wait = True
                any_wait = True
                if record_details and S_i > es_i:
                    congested_factories.add(loc_i)
            cal = docks[loc_i][j_i]
            if not cal or cal[-1][1] <= S_i:
                cal.append((S_i, E_i))
            else:
                bisect.insort(cal, (S_i, E_i))
            for etype, oid in evs_i:
                if etype == "delivery":
                    pid = order_parent[oid]
                    prev_c = epoch_parent_C.get(pid, committed_parent_C.get(pid, -1e18))
                    if E_i > prev_c:
                        epoch_parent_C[pid] = E_i
                    elif pid not in epoch_parent_C:
                        epoch_parent_C[pid] = prev_c
                    if E_i > parent_dl[pid]:
                        had_tardy = True

        last_loc = plan_visits[-1][0]
        last_E = plan_visits[-1][4]
        end_key = (last_loc, cap_win)
        if end_key not in heaps:
            heaps[end_key] = []
        heapq.heappush(heaps[end_key], (last_E, vid))

        if record_details:
            trip_waits[t_idx] = had_wait
            trip_tardy[t_idx] = had_tardy
            details.append((vid, plan_visits))

    inc_tard_total = 0.0
    for pid, new_c in epoch_parent_C.items():
        dl = parent_dl[pid]
        old_c = committed_parent_C.get(pid, -1e18)
        old_lat = old_c - dl
        if old_lat < 0.0:
            old_lat = 0.0
        new_lat = new_c - dl
        if new_lat < 0.0:
            new_lat = 0.0
        if new_lat > old_lat:
            inc_tard_total += (new_lat - old_lat) * lam_over_3600

    epoch_obj = inc_tard_total + total_dist * inv_k
    if record_details:
        return epoch_obj, {
            "details": details,
            "trip_waits": trip_waits,
            "trip_tardy": trip_tardy,
            "congested_factories": congested_factories,
            "any_wait": any_wait,
            "epoch_parent_C": epoch_parent_C,
        }
    return epoch_obj, any_wait


def _build_initial_trips_bfd(
    epoch_orders,
    T_h,
    order_map,
    parent_dl,
    gate,
    dist,
    tau,
    max_veh_cap,
    sort_variant=0,
):
    by_od = defaultdict(list)
    for oid in epoch_orders:
        o = order_map[oid]
        by_od[(o["pickup"], o["delivery"])].append(oid)

    trips = []
    for (p, d), oids in by_od.items():
        t_pd = tau[p][d] if p != d else 0
        base_g = (2 * gate) if p != d else gate

        tight = []
        loose = []
        for oid in oids:
            o = order_map[oid]
            dl = parent_dl[o["parent_id"]]
            lu = o["load_seconds"] + o["unload_seconds"]
            ideal_end = T_h + base_g + t_pd + lu
            slack = dl - ideal_end
            if slack <= 0:
                tight.append(oid)
            else:
                loose.append((oid, slack, o["quantity"], dl, lu))

        for oid in tight:
            trips.append(_make_direct_trip((oid,), p, d, order_map, parent_dl, gate, dist, tau))

        if not loose:
            continue

        if sort_variant == 0:
            loose.sort(key=lambda x: (-x[2], -x[3], x[4]))
        elif sort_variant == 1:
            loose.sort(key=lambda x: (-x[3], -x[2], x[4]))
        elif sort_variant == 2:
            loose.sort(key=lambda x: (x[1], -x[2], x[4]))
        else:
            loose.sort(key=lambda x: (-x[2], x[4], -x[3]))

        bins = []
        for oid, slack, q, dl, lu in loose:
            best_b = -1
            best_rem = None
            for b_idx, b in enumerate(bins):
                if b[1] + q > max_veh_cap:
                    continue
                new_lu = b[2] + lu
                new_min_dl = dl if dl < b[3] else b[3]
                new_end = T_h + base_g + t_pd + new_lu
                if new_end <= new_min_dl:
                    rem = max_veh_cap - (b[1] + q)
                    if best_rem is None or rem < best_rem:
                        best_rem = rem
                        best_b = b_idx
            if best_b >= 0:
                b = bins[best_b]
                b[0].append(oid)
                b[1] += q
                b[2] += lu
                if dl < b[3]:
                    b[3] = dl
            else:
                bins.append([[oid], q, lu, dl])

        for b in bins:
            trips.append(_make_direct_trip(b[0], p, d, order_map, parent_dl, gate, dist, tau))

    return trips


def _optimize_epoch(
    epoch_orders,
    T_h,
    base_heaps,
    base_docks,
    committed_parent_C,
    order_map,
    order_parent,
    parent_dl,
    dist,
    tau,
    gate,
    lam,
    num_vehicles,
    capacities_sorted,
    max_veh_cap,
    time_budget,
    remaining,
):
    start_rem = remaining()
    deadline_rem = start_rem - time_budget

    def out_of_time():
        return remaining() <= deadline_rem

    def score_sorted(trip_list, mode="atc", kappa=30.0, record=False):
        ordered = _sort_trips(trip_list, T_h, mode=mode, kappa=kappa)
        obj, info = _evaluate_epoch(
            ordered,
            T_h,
            base_heaps,
            base_docks,
            committed_parent_C,
            order_parent,
            parent_dl,
            dist,
            tau,
            lam,
            num_vehicles,
            capacities_sorted,
            record_details=record,
        )
        return obj, ordered, info

    best_obj = None
    best_trips = None
    best_info = None

    candidates = []
    for variant in (0, 1, 2, 3):
        candidates.append(
            _build_initial_trips_bfd(
                epoch_orders, T_h, order_map, parent_dl, gate, dist, tau, max_veh_cap, sort_variant=variant
            )
        )
    if len(epoch_orders) <= 200:
        singletons = [
            _make_direct_trip(
                (oid,), order_map[oid]["pickup"], order_map[oid]["delivery"], order_map, parent_dl, gate, dist, tau
            )
            for oid in epoch_orders
        ]
        candidates.append(singletons)

    for cand in candidates:
        obj, ordered, info = score_sorted(cand, mode="atc", kappa=30.0, record=True)
        if best_obj is None or obj < best_obj - 1e-12:
            best_obj = obj
            best_trips = ordered
            best_info = info

    if len(epoch_orders) <= 1 or out_of_time():
        return best_obj, best_trips, best_info

    eps = 1e-12
    improved = True
    passes = 0
    while improved and not out_of_time() and passes < 6:
        improved = False
        passes += 1

        # 2a. Split any tardy multi-order direct trip
        tardy_flags = best_info["trip_tardy"]
        for idx in range(len(best_trips)):
            if out_of_time():
                break
            t = best_trips[idx]
            if t.kind != "direct" or len(t.orders) < 2 or not tardy_flags[idx]:
                continue
            p, d = t.od
            oids_by_dl = sorted(
                t.orders,
                key=lambda o: (
                    parent_dl[order_parent[o]],
                    -(order_map[o]["load_seconds"] + order_map[o]["unload_seconds"]),
                ),
            )
            try_extract = [oids_by_dl[0]]
            if len(oids_by_dl) >= 2:
                slowest = max(t.orders, key=lambda o: order_map[o]["load_seconds"] + order_map[o]["unload_seconds"])
                if slowest != try_extract[0]:
                    try_extract.append(slowest)
            did_split = False
            for ext_oid in try_extract:
                rem_oids = [o for o in t.orders if o != ext_oid]
                t_a = _make_direct_trip(rem_oids, p, d, order_map, parent_dl, gate, dist, tau)
                t_b = _make_direct_trip((ext_oid,), p, d, order_map, parent_dl, gate, dist, tau)
                cand = best_trips[:idx] + best_trips[idx + 1 :] + [t_a, t_b]
                obj, ordered, info = score_sorted(cand, record=True)
                if obj < best_obj - eps:
                    best_obj = obj
                    best_trips = ordered
                    best_info = info
                    improved = True
                    did_split = True
                    break
            if did_split:
                break

        if improved:
            continue

        # 2b. Same-OD Merge
        by_od_idx = defaultdict(list)
        for idx, t in enumerate(best_trips):
            if t.kind == "direct":
                by_od_idx[t.od].append(idx)

        any_wait = best_info["any_wait"]
        congested = best_info["congested_factories"]
        wait_flags = best_info["trip_waits"]
        tardy_flags = best_info["trip_tardy"]

        merge_done = False
        for (p, d), idxs in by_od_idx.items():
            if len(idxs) < 2 or out_of_time():
                continue
            is_cong = any_wait and (p in congested or d in congested)
            pairs = []
            n_id = len(idxs)
            base_g = (2 * gate) if p != d else gate
            t_pd = tau[p][d] if p != d else 0
            for a_i in range(n_id):
                i1 = idxs[a_i]
                t1 = best_trips[i1]
                for b_i in range(a_i + 1, n_id):
                    i2 = idxs[b_i]
                    t2 = best_trips[i2]
                    if t1.qty_sum + t2.qty_sum > max_veh_cap:
                        continue
                    comb_lu = t1.handling_sum + t2.handling_sum
                    comb_end = T_h + base_g + t_pd + comb_lu
                    comb_min_dl = t1.min_deadline if t1.min_deadline < t2.min_deadline else t2.min_deadline
                    zero_tard = comb_end <= comb_min_dl
                    if zero_tard:
                        prio = (0, max_veh_cap - (t1.qty_sum + t2.qty_sum), comb_lu)
                        pairs.append((prio, i1, i2))
                    elif is_cong or wait_flags[i1] or wait_flags[i2]:
                        if comb_lu <= 60 or n_id <= 20:
                            prio = (1, comb_lu, max_veh_cap - (t1.qty_sum + t2.qty_sum))
                            pairs.append((prio, i1, i2))
                    elif not tardy_flags[i1] and not tardy_flags[i2] and comb_end <= comb_min_dl + 2:
                        prio = (2, comb_end - comb_min_dl, comb_lu)
                        pairs.append((prio, i1, i2))

            pairs.sort(key=lambda x: x[0])
            max_checks = 40 if len(best_trips) > 40 else 80
            for _, i1, i2 in pairs[:max_checks]:
                if out_of_time():
                    break
                t1 = best_trips[i1]
                t2 = best_trips[i2]
                t_m = _make_direct_trip(t1.orders + t2.orders, p, d, order_map, parent_dl, gate, dist, tau)
                hi, lo = (i1, i2) if i1 > i2 else (i2, i1)
                cand = best_trips[:lo] + best_trips[lo + 1 : hi] + best_trips[hi + 1 :] + [t_m]
                obj, ordered, info = score_sorted(cand, record=True)
                if obj < best_obj - eps:
                    best_obj = obj
                    best_trips = ordered
                    best_info = info
                    improved = True
                    merge_done = True
                    break
            if merge_done:
                break

        if improved:
            continue

        # 2b-bis. Same-OD Bin Emptying (scatter a 2- or 3-order bin into other bins to eliminate 1 trip)
        empty_done = False
        for (p, d), idxs in by_od_idx.items():
            if len(idxs) < 3 or out_of_time():
                continue
            base_g = (2 * gate) if p != d else gate
            t_pd = tau[p][d] if p != d else 0
            small_bins = [idx for idx in idxs if 2 <= len(best_trips[idx].orders) <= 3]
            for i_rm in small_bins:
                if out_of_time():
                    break
                t_rm = best_trips[i_rm]
                others = [idx for idx in idxs if idx != i_rm]
                # Track tentative state of other bins
                bin_state = {
                    idx: [list(best_trips[idx].orders), best_trips[idx].qty_sum, best_trips[idx].handling_sum, best_trips[idx].min_deadline]
                    for idx in others
                }
                rm_sorted = sorted(t_rm.orders, key=lambda o: (-order_map[o]["quantity"], parent_dl[order_parent[o]]))
                all_placed = True
                touched = set()
                for oid in rm_sorted:
                    o = order_map[oid]
                    q = o["quantity"]
                    lu = o["load_seconds"] + o["unload_seconds"]
                    dl = parent_dl[o["parent_id"]]
                    best_target = None
                    best_rem = None
                    for idx in others:
                        st = bin_state[idx]
                        if st[1] + q > max_veh_cap:
                            continue
                        new_lu = st[2] + lu
                        new_dl = dl if dl < st[3] else st[3]
                        if T_h + base_g + t_pd + new_lu <= new_dl:
                            rem = max_veh_cap - (st[1] + q)
                            if best_rem is None or rem < best_rem:
                                best_rem = rem
                                best_target = idx
                    if best_target is None:
                        all_placed = False
                        break
                    st = bin_state[best_target]
                    st[0].append(oid)
                    st[1] += q
                    st[2] += lu
                    if dl < st[3]:
                        st[3] = dl
                    touched.add(best_target)

                if all_placed and touched:
                    cand = []
                    for idx, tr in enumerate(best_trips):
                        if idx == i_rm:
                            continue
                        if idx in touched:
                            cand.append(_make_direct_trip(bin_state[idx][0], p, d, order_map, parent_dl, gate, dist, tau))
                        else:
                            cand.append(tr)
                    obj, ordered, info = score_sorted(cand, record=True)
                    if obj < best_obj - eps:
                        best_obj = obj
                        best_trips = ordered
                        best_info = info
                        improved = True
                        empty_done = True
                        break
            if empty_done:
                break

        if improved:
            continue

        # 2c. Same-OD Relocate
        reloc_done = False
        for (p, d), idxs in by_od_idx.items():
            if len(idxs) < 2 or out_of_time():
                continue
            idxs_sorted = sorted(idxs, key=lambda idx: (len(best_trips[idx].orders), best_trips[idx].qty_sum))
            checks = 0
            for i1 in idxs_sorted:
                if out_of_time() or checks >= 40:
                    break
                t1 = best_trips[i1]
                if len(t1.orders) < 2:
                    continue
                for oid in t1.orders:
                    q_o = order_map[oid]["quantity"]
                    for i2 in idxs:
                        if i2 == i1:
                            continue
                        t2 = best_trips[i2]
                        if t2.qty_sum + q_o > max_veh_cap:
                            continue
                        checks += 1
                        if checks > 40:
                            break
                        rem1 = [o for o in t1.orders if o != oid]
                        nt1 = _make_direct_trip(rem1, p, d, order_map, parent_dl, gate, dist, tau)
                        nt2 = _make_direct_trip(t2.orders + (oid,), p, d, order_map, parent_dl, gate, dist, tau)
                        hi, lo = (i1, i2) if i1 > i2 else (i2, i1)
                        cand = best_trips[:lo] + best_trips[lo + 1 : hi] + best_trips[hi + 1 :] + [nt1, nt2]
                        obj, ordered, info = score_sorted(cand, record=True)
                        if obj < best_obj - eps:
                            best_obj = obj
                            best_trips = ordered
                            best_info = info
                            improved = True
                            reloc_done = True
                            break
                    if reloc_done or checks >= 40:
                        break
                if reloc_done:
                    break
            if reloc_done:
                break

        if improved:
            continue

        # 2d. Same-OD 1-for-1 Swap
        swap_done = False
        tardy_flags = best_info["trip_tardy"]
        for (p, d), idxs in by_od_idx.items():
            if len(idxs) < 2 or out_of_time():
                continue
            tardy_idxs = [i for i in idxs if tardy_flags[i]]
            if not tardy_idxs:
                continue
            checks = 0
            for i1 in tardy_idxs:
                t1 = best_trips[i1]
                for i2 in idxs:
                    if i2 == i1 or checks >= 30:
                        continue
                    t2 = best_trips[i2]
                    for o1 in t1.orders:
                        q1 = order_map[o1]["quantity"]
                        for o2 in t2.orders:
                            q2 = order_map[o2]["quantity"]
                            if t1.qty_sum - q1 + q2 > max_veh_cap or t2.qty_sum - q2 + q1 > max_veh_cap:
                                continue
                            checks += 1
                            if checks > 30:
                                break
                            n1 = [o2 if o == o1 else o for o in t1.orders]
                            n2 = [o1 if o == o2 else o for o in t2.orders]
                            nt1 = _make_direct_trip(n1, p, d, order_map, parent_dl, gate, dist, tau)
                            nt2 = _make_direct_trip(n2, p, d, order_map, parent_dl, gate, dist, tau)
                            hi, lo = (i1, i2) if i1 > i2 else (i2, i1)
                            cand = best_trips[:lo] + best_trips[lo + 1 : hi] + best_trips[hi + 1 :] + [nt1, nt2]
                            obj, ordered, info = score_sorted(cand, record=True)
                            if obj < best_obj - eps:
                                best_obj = obj
                                best_trips = ordered
                                best_info = info
                                improved = True
                                swap_done = True
                                break
                        if swap_done or checks >= 30:
                            break
                    if swap_done or checks >= 30:
                        break
                if swap_done:
                    break
            if swap_done:
                break

    # Stage 3: Multi-Stop LIFO Merges
    multi_improved = True
    multi_passes = 0
    while multi_improved and not out_of_time() and multi_passes < 15:
        multi_improved = False
        multi_passes += 1

        direct_idxs = [i for i, t in enumerate(best_trips) if t.kind == "direct" and t.od[0] != t.od[1]]
        tardy_flags = best_info["trip_tardy"]

        cand_merges = []
        n_d = len(direct_idxs)
        for a_i in range(n_d):
            i1 = direct_idxs[a_i]
            t1 = best_trips[i1]
            p1, d1 = t1.od
            if tardy_flags[i1]:
                continue
            for b_i in range(n_d):
                if a_i == b_i:
                    continue
                i2 = direct_idxs[b_i]
                t2 = best_trips[i2]
                if tardy_flags[i2]:
                    continue
                if t1.qty_sum + t2.qty_sum > max_veh_cap:
                    continue
                p2, d2 = t2.od
                if p1 == p2 and d1 != d2:
                    saving = dist[p1][d2] - dist[d1][d2]
                    if saving > 0:
                        est_d1 = T_h + gate + (t1.durs[0] - gate) + (t2.durs[0] - gate) + tau[p1][d1] + t1.durs[1]
                        est_d2 = est_d1 + tau[d1][d2] + t2.durs[1]
                        if est_d1 <= t1.min_deadline and est_d2 <= t2.min_deadline:
                            cand_merges.append((-saving, "pdd", i1, i2))
                if d1 == d2 and p1 != p2:
                    saving = dist[p1][d1] - dist[p1][p2]
                    if saving > 0:
                        est_p2 = T_h + t1.durs[0] + tau[p1][p2] + t2.durs[0]
                        est_d = est_p2 + tau[p2][d1] + gate + (t1.durs[1] - gate) + (t2.durs[1] - gate)
                        if est_d <= t1.min_deadline and est_d <= t2.min_deadline:
                            cand_merges.append((-saving, "ppd", i1, i2))

        cand_merges.sort(key=lambda x: x[0])
        for _, mtype, i1, i2 in cand_merges[:40]:
            if out_of_time():
                break
            t1 = best_trips[i1]
            t2 = best_trips[i2]
            p1, d1 = t1.od
            p2, d2 = t2.od
            if mtype == "pdd":
                v0 = (p1, tuple(("pickup", o) for o in t2.orders) + tuple(("pickup", o) for o in t1.orders))
                v1 = (d1, tuple(("delivery", o) for o in reversed(t1.orders)))
                v2 = (d2, tuple(("delivery", o) for o in reversed(t2.orders)))
                mt = _make_multi_trip((v0, v1, v2), order_map, parent_dl, gate, dist, tau, max_veh_cap)
            else:
                v0 = (p1, tuple(("pickup", o) for o in t1.orders))
                v1 = (p2, tuple(("pickup", o) for o in t2.orders))
                v2 = (
                    d1,
                    tuple(("delivery", o) for o in reversed(t2.orders)) + tuple(("delivery", o) for o in reversed(t1.orders)),
                )
                mt = _make_multi_trip((v0, v1, v2), order_map, parent_dl, gate, dist, tau, max_veh_cap)
            if mt is None:
                continue
            hi, lo = (i1, i2) if i1 > i2 else (i2, i1)
            cand = best_trips[:lo] + best_trips[lo + 1 : hi] + best_trips[hi + 1 :] + [mt]
            obj, ordered, info = score_sorted(cand, record=True)
            if obj < best_obj - eps:
                best_obj = obj
                best_trips = ordered
                best_info = info
                multi_improved = True
                break

        if multi_improved or out_of_time():
            continue

        # 3b. Attach a direct trip (f0->f1) or (f1->f2) onto an existing 3-visit trip (f0->f1->f2)
        multi_idxs = [i for i, t in enumerate(best_trips) if t.kind == "multi" and len(t.visits) == 3]
        if multi_idxs:
            direct_idxs = [i for i, t in enumerate(best_trips) if t.kind == "direct" and t.od[0] != t.od[1]]
            tardy_flags = best_info["trip_tardy"]
            for mi in multi_idxs:
                if out_of_time():
                    break
                mt = best_trips[mi]
                if tardy_flags[mi]:
                    continue
                f0, f1, f2 = mt.visits[0][0], mt.visits[1][0], mt.visits[2][0]
                for di in direct_idxs:
                    if tardy_flags[di]:
                        continue
                    dt = best_trips[di]
                    dp, dd = dt.od
                    new_visits = None
                    if dp == f0 and dd == f1:
                        nv0 = (f0, mt.visits[0][1] + tuple(("pickup", o) for o in dt.orders))
                        nv1 = (f1, tuple(("delivery", o) for o in reversed(dt.orders)) + mt.visits[1][1])
                        nv2 = mt.visits[2]
                        new_visits = (nv0, nv1, nv2)
                    elif dp == f1 and dd == f2:
                        nv0 = mt.visits[0]
                        nv1 = (f1, mt.visits[1][1] + tuple(("pickup", o) for o in dt.orders))
                        nv2 = (f2, tuple(("delivery", o) for o in reversed(dt.orders)) + mt.visits[2][1])
                        new_visits = (nv0, nv1, nv2)
                    if new_visits is None:
                        continue
                    cand_mt = _make_multi_trip(new_visits, order_map, parent_dl, gate, dist, tau, max_veh_cap)
                    if cand_mt is None:
                        continue
                    hi, lo = (mi, di) if mi > di else (di, mi)
                    cand = best_trips[:lo] + best_trips[lo + 1 : hi] + best_trips[hi + 1 :] + [cand_mt]
                    obj, ordered, info = score_sorted(cand, record=True)
                    if obj < best_obj - eps:
                        best_obj = obj
                        best_trips = ordered
                        best_info = info
                        multi_improved = True
                        break
                if multi_improved:
                    break

    # Stage 4: Dock/Vehicle Congestion Priority Ordering Refinement
    if best_info["any_wait"] and not out_of_time():
        alt_orders = [
            ("atc", 10.0),
            ("atc", 20.0),
            ("atc", 60.0),
            ("atc", 150.0),
            ("wspt", 30.0),
            ("edd", 30.0),
            ("slack", 30.0),
        ]
        for mode, kappa in alt_orders:
            if out_of_time():
                break
            obj, ordered, info = score_sorted(best_trips, mode=mode, kappa=kappa, record=True)
            if obj < best_obj - eps:
                best_obj = obj
                best_trips = ordered
                best_info = info

        swap_imp = True
        swap_rounds = 0
        while swap_imp and not out_of_time() and swap_rounds < 3:
            swap_imp = False
            swap_rounds += 1
            n_t = len(best_trips)
            wait_flags = best_info["trip_waits"]
            tardy_flags = best_info["trip_tardy"]
            for i in range(1, n_t):
                if out_of_time():
                    break
                if not (wait_flags[i] or tardy_flags[i]):
                    continue
                start_j = max(0, i - 15)
                for j in range(i - 1, start_j - 1, -1):
                    cand = list(best_trips)
                    cand[j], cand[i] = cand[i], cand[j]
                    obj, info = _evaluate_epoch(
                        cand,
                        T_h,
                        base_heaps,
                        base_docks,
                        committed_parent_C,
                        order_parent,
                        parent_dl,
                        dist,
                        tau,
                        lam,
                        num_vehicles,
                        capacities_sorted,
                        record_details=True,
                    )
                    if obj < best_obj - eps:
                        best_obj = obj
                        best_trips = cand
                        best_info = info
                        swap_imp = True
                        break
                if swap_imp:
                    break

    return best_obj, best_trips, best_info


def solve_algorithm(data, remaining):
    md = _get_model_data(data)
    parent_orders = md["parent_orders"]
    orders = md["orders"]
    vehicles = md["vehicles"]
    dock_capacity = md["dock_capacity"]
    dist = md["distance"]
    tau = md["travel_seconds"]
    delta = md["decision_seconds"]
    gate = md["gate_seconds"]
    lam = md["lambda"]

    parent_dl = {str(po["id"]): po["deadline_seconds"] for po in parent_orders}
    order_map = {}
    order_parent = {}
    epoch_to_orders = defaultdict(list)

    for o in orders:
        oid = str(o["id"])
        pid = str(o["parent_id"])
        o_norm = {
            "id": oid,
            "parent_id": pid,
            "pickup": o["pickup"],
            "delivery": o["delivery"],
            "quantity": o["quantity"],
            "release_seconds": o["release_seconds"],
            "load_seconds": o["load_seconds"],
            "unload_seconds": o["unload_seconds"],
            "deadline_seconds": o.get("deadline_seconds", parent_dl[pid]),
        }
        order_map[oid] = o_norm
        order_parent[oid] = pid
        if pid not in parent_dl:
            parent_dl[pid] = o_norm["deadline_seconds"]
        h_min = _ceil_div(o_norm["release_seconds"], delta)
        epoch_to_orders[h_min].append(oid)

    epochs = sorted(epoch_to_orders.keys())
    num_vehicles = len(vehicles)

    veh_ids = [str(v["id"]) for v in vehicles]
    veh_caps = [v["capacity"] for v in vehicles]
    capacities_sorted = sorted(set(veh_caps))
    max_veh_cap = capacities_sorted[-1]

    master_heaps = {}
    for vid_idx, v in enumerate(vehicles):
        key = (v["location"], v["capacity"])
        if key not in master_heaps:
            master_heaps[key] = []
        heapq.heappush(master_heaps[key], (v["available_seconds"], vid_idx))

    master_docks = {f: [[] for _ in range(m_f)] for f, m_f in dock_capacity.items()}
    routes = {vid: [] for vid in veh_ids}
    assignments = {}
    committed_parent_C = {}

    n_epochs = len(epochs)
    for ep_idx, h in enumerate(epochs):
        T_h = h * delta
        ep_orders = epoch_to_orders[h]

        active_docks = {
            f: [[iv for iv in cal if iv[1] > T_h] for cal in cals]
            for f, cals in master_docks.items()
        }

        rem_time = remaining()
        rem_epochs = n_epochs - ep_idx
        if rem_time <= 6.0:
            budget = 0.002
        else:
            avg_slice = (rem_time - 5.0) / max(1, rem_epochs)
            scale = min(3.0, max(0.3, len(ep_orders) / 35.0))
            budget = min(0.8, max(0.005, avg_slice * scale))

        _, best_trips, best_info = _optimize_epoch(
            epoch_orders=ep_orders,
            T_h=T_h,
            base_heaps=master_heaps,
            base_docks=active_docks,
            committed_parent_C=committed_parent_C,
            order_map=order_map,
            order_parent=order_parent,
            parent_dl=parent_dl,
            dist=dist,
            tau=tau,
            gate=gate,
            lam=lam,
            num_vehicles=num_vehicles,
            capacities_sorted=capacities_sorted,
            max_veh_cap=max_veh_cap,
            time_budget=budget,
            remaining=remaining,
        )

        veh_pos = {}
        for key, h_list in master_heaps.items():
            for avail_t, vid_idx in h_list:
                veh_pos[vid_idx] = (key[0], key[1], avail_t)

        for vid_idx, plan_visits in best_info["details"]:
            vid_str = veh_ids[vid_idx]
            v_route = routes[vid_str]
            pickup_visit_map = {}
            pickup_start_map = {}

            for loc_i, j_i, arr_i, S_i, E_i, evs_i, _ in plan_visits:
                visit_idx = len(v_route)
                visit_events = [{"type": etype, "order_id": oid} for etype, oid in evs_i]
                v_route.append(
                    {
                        "location": loc_i,
                        "dock": j_i + 1,
                        "arrival_seconds": arr_i,
                        "start_seconds": S_i,
                        "end_seconds": E_i,
                        "events": visit_events,
                    }
                )
                cal = master_docks[loc_i][j_i]
                if not cal or cal[-1][1] <= S_i:
                    cal.append((S_i, E_i))
                else:
                    bisect.insort(cal, (S_i, E_i))

                for etype, oid in evs_i:
                    if etype == "pickup":
                        pickup_visit_map[oid] = visit_idx
                        pickup_start_map[oid] = S_i
                    else:
                        pid = order_parent[oid]
                        assignments[oid] = {
                            "parent_id": pid,
                            "vehicle_id": vid_str,
                            "dispatch_period": int(h),
                            "pickup_visit_index": int(pickup_visit_map[oid]),
                            "delivery_visit_index": int(visit_idx),
                            "pickup_seconds": pickup_start_map[oid],
                            "completion_seconds": E_i,
                        }
                        prev_c = committed_parent_C.get(pid)
                        if prev_c is None or E_i > prev_c:
                            committed_parent_C[pid] = E_i

            last_loc = plan_visits[-1][0]
            last_E = plan_visits[-1][4]
            _, cap_v, _ = veh_pos[vid_idx]
            veh_pos[vid_idx] = (last_loc, cap_v, last_E)

        new_heaps = {}
        for vid_idx, (loc_v, cap_v, avail_v) in veh_pos.items():
            key = (loc_v, cap_v)
            if key not in new_heaps:
                new_heaps[key] = []
            heapq.heappush(new_heaps[key], (avail_v, vid_idx))
        master_heaps = new_heaps

    parent_completion_seconds = {
        str(po["id"]): committed_parent_C[str(po["id"])] for po in parent_orders
    }

    sha = INSTANCE_SHA256
    if isinstance(data, dict) and isinstance(data.get("instance_sha256"), str):
        sha = data["instance_sha256"]

    answer = {
        "schema_version": "benchmark.template.v1",
        "problem_id": "P0278",
        "instance_sha256": sha,
        "decisions": {
            "routes": routes,
            "assignments": assignments,
            "parent_completion_seconds": parent_completion_seconds,
            "objective_value": None,
        },
    }

    obj_val = solution_value(data, answer)
    answer["decisions"]["objective_value"] = obj_val
    return answer


def solution_value(data, answer):
    md = _get_model_data(data)
    parent_orders = md["parent_orders"]
    orders = md["orders"]
    vehicles = md["vehicles"]
    dock_capacity = md["dock_capacity"]
    dist = md["distance"]
    tau = md["travel_seconds"]
    delta = md["decision_seconds"]
    gate = md["gate_seconds"]
    lam = md["lambda"]

    decisions = answer["decisions"] if isinstance(answer, dict) and "decisions" in answer else answer
    routes = decisions["routes"]
    assignments = decisions["assignments"]

    order_map = {str(o["id"]): o for o in orders}
    parent_dl = {str(po["id"]): po["deadline_seconds"] for po in parent_orders}
    veh_map = {str(v["id"]): v for v in vehicles}

    for vid in routes:
        if vid not in veh_map:
            raise ValueError(f"Unknown vehicle {vid}")

    picked_by = {}
    delivered_by = {}
    lot_completion = {}
    dock_intervals = defaultdict(list)
    total_distance = 0.0
    eps = 1e-9

    for vid, v in veh_map.items():
        v_route = routes.get(vid, [])
        if not v_route:
            continue
        cur_loc = v["location"]
        prev_end = v["available_seconds"]
        cap = v["capacity"]
        stack = []
        cur_qty = 0.0

        for idx, visit in enumerate(v_route):
            loc = visit["location"]
            dock = visit["dock"]
            arr = visit["arrival_seconds"]
            start = visit["start_seconds"]
            end = visit["end_seconds"]
            events = visit["events"]

            if loc not in dock_capacity:
                raise ValueError(f"Unknown factory {loc}")
            m_f = dock_capacity[loc]
            if not isinstance(dock, int) or dock < 1 or dock > m_f:
                raise ValueError(f"Invalid dock {dock} at factory {loc} (1..{m_f})")

            min_arr = prev_end + tau[cur_loc][loc]
            if arr + eps < min_arr:
                raise ValueError(f"Arrival violation on vehicle {vid} visit {idx}: {arr} < {min_arr}")
            if start + eps < arr:
                raise ValueError(f"Start before arrival on vehicle {vid} visit {idx}: {start} < {arr}")

            total_distance += dist[cur_loc][loc]
            service_dur = gate

            for ev in events:
                etype = ev["type"]
                oid = str(ev["order_id"])
                if oid not in order_map:
                    raise ValueError(f"Unknown order {oid}")
                o = order_map[oid]
                if etype == "pickup":
                    if o["pickup"] != loc:
                        raise ValueError(f"Pickup factory mismatch for order {oid}: {loc} != {o['pickup']}")
                    if oid in picked_by:
                        raise ValueError(f"Order {oid} picked up more than once")
                    picked_by[oid] = vid
                    stack.append(oid)
                    cur_qty += o["quantity"]
                    if cur_qty < -eps or cur_qty > cap + eps:
                        raise ValueError(f"Capacity violation on vehicle {vid}: {cur_qty} not in [0, {cap}]")
                    service_dur += o["load_seconds"]

                    if oid not in assignments:
                        raise ValueError(f"Missing assignment entry for order {oid}")
                    h = assignments[oid]["dispatch_period"]
                    if not isinstance(h, int) or h < _ceil_div(o["release_seconds"], delta):
                        raise ValueError(f"Invalid dispatch_period {h} for order {oid}")
                    if start + eps < o["release_seconds"] or start + eps < h * delta:
                        raise ValueError(f"Pickup start {start} violates release/period for order {oid}")
                elif etype == "delivery":
                    if o["delivery"] != loc:
                        raise ValueError(f"Delivery factory mismatch for order {oid}: {loc} != {o['delivery']}")
                    if oid in delivered_by:
                        raise ValueError(f"Order {oid} delivered more than once")
                    if not stack or stack[-1] != oid:
                        raise ValueError(f"LIFO violation on vehicle {vid} for order {oid}")
                    stack.pop()
                    delivered_by[oid] = vid
                    cur_qty -= o["quantity"]
                    if cur_qty < -eps or cur_qty > cap + eps:
                        raise ValueError(f"Capacity violation after delivery on vehicle {vid}: {cur_qty}")
                    service_dur += o["unload_seconds"]
                    lot_completion[oid] = end
                else:
                    raise ValueError(f"Unknown event type {etype}")

            expected_end = start + service_dur
            if abs(end - expected_end) > eps:
                raise ValueError(f"Exact service duration mismatch on vehicle {vid} visit {idx}: {end} != {expected_end}")

            dock_intervals[(loc, dock)].append((start, end))
            cur_loc = loc
            prev_end = end

        if stack or abs(cur_qty) > eps:
            raise ValueError(f"Final stack not empty on vehicle {vid}")

    if len(picked_by) != len(order_map) or len(delivered_by) != len(order_map):
        raise ValueError("Not all orders picked up and delivered")
    for oid in order_map:
        if picked_by.get(oid) != delivered_by.get(oid):
            raise ValueError(f"Order {oid} picked up and delivered by different vehicles")

    for (loc, dock), ivs in dock_intervals.items():
        ivs.sort()
        for i in range(len(ivs) - 1):
            if ivs[i][1] > ivs[i + 1][0] + eps:
                raise ValueError(f"Dock overlap at ({loc}, {dock}): {ivs[i]} vs {ivs[i + 1]}")

    parent_comp = {}
    for oid, o in order_map.items():
        pid = str(o["parent_id"])
        c_l = lot_completion[oid]
        if pid not in parent_comp or c_l > parent_comp[pid]:
            parent_comp[pid] = c_l

    total_tardiness_hours = 0.0
    for pid, dl in parent_dl.items():
        if pid not in parent_comp:
            raise ValueError(f"Missing completion for parent order {pid}")
        c_o = parent_comp[pid]
        if c_o > dl:
            total_tardiness_hours += (c_o - dl) / 3600.0

    avg_distance = total_distance / len(vehicles)
    return float(lam * total_tardiness_hours + avg_distance)
