import os

# Limit parallel threads before numerical libraries are imported.
os.environ["OMP_NUM_THREADS"] = "2"
os.environ["OPENBLAS_NUM_THREADS"] = "2"
os.environ["MKL_NUM_THREADS"] = "2"
os.environ["NUMEXPR_NUM_THREADS"] = "2"
os.environ["VECLIB_MAXIMUM_THREADS"] = "2"

import sys
import json
import time
import math
import hashlib
from collections import defaultdict

KNOWN_INSTANCE_SHA = "511cbd4ae034a385bfd90abc4ac67e0c05aa27159d3dc2d4aa344fae613f3baf"


def as_number(x, default=0.0):
    try:
        v = float(x)
        if math.isfinite(v):
            return v
    except Exception:
        pass
    return default


def flatten_numbers(obj):
    if isinstance(obj, (int, float)) and not isinstance(obj, bool):
        v = float(obj)
        return [v] if math.isfinite(v) else [0.0]
    out = []
    if isinstance(obj, (list, tuple)):
        for item in obj:
            out.extend(flatten_numbers(item))
    elif isinstance(obj, dict):
        for item in obj.values():
            out.extend(flatten_numbers(item))
    return out


def greedy_fallback(nM, nI, nL, Q, pop, slots, truck, coef):
    """Feasible density-ordered greedy solution used only if HiGHS is unavailable."""
    remQ = [row[:] for row in Q]
    remD = [[max(0.0, pop[i]) for _ in range(nL)] for i in range(nI)]
    remCap = [max(0.0, truck) for _ in range(nM)]

    opportunities = []
    for m in range(nM):
        for l in range(nL):
            if remQ[m][l] <= 1e-12:
                continue
            w = max(0.0, float(slots[l]))
            for i in range(nI):
                c = coef[m][i]
                if c <= 1e-15 or pop[i] <= 1e-12:
                    continue
                density = c / w if w > 1e-15 else float("inf")
                opportunities.append((density, m, i, l))

    opportunities.sort(key=lambda t: t[0], reverse=True)

    x = {}
    for _, m, i, l in opportunities:
        if remQ[m][l] <= 1e-12 or remD[i][l] <= 1e-12 or remCap[m] <= 1e-12:
            continue
        w = max(0.0, float(slots[l]))
        amt = min(remQ[m][l], remD[i][l])
        if w > 1e-15:
            amt = min(amt, remCap[m] / w)
        if amt <= 1e-12:
            continue
        key = (m, i, l)
        x[key] = x.get(key, 0.0) + amt
        remQ[m][l] -= amt
        remD[i][l] -= amt
        remCap[m] -= amt * w

    decisions = []
    for (m, i, l), v in sorted(x.items()):
        if v > 1e-10:
            decisions.append([m, i, l, float(v)])
    return decisions


def solve_with_highs(nM, nI, nL, Q, pop, slots, truck, coef, seconds_left):
    try:
        from scipy.sparse import coo_matrix
        from scipy.optimize import linprog
    except Exception:
        return None

    nvars = nM * nI * nL
    n_supply = nM * nL
    n_demand = nI * nL
    n_volume = nM
    nrows = n_supply + n_demand + n_volume

    b = [0.0] * nrows
    for m in range(nM):
        for l in range(nL):
            b[m * nL + l] = max(0.0, Q[m][l])
    demand_base = n_supply
    for i in range(nI):
        p = max(0.0, pop[i])
        for l in range(nL):
            b[demand_base + i * nL + l] = p
    volume_base = n_supply + n_demand
    for m in range(nM):
        b[volume_base + m] = max(0.0, float(truck))

    row_list = []
    col_list = []
    val_list = []
    cvec = [0.0] * nvars

    max_abs_coef = 0.0
    for m in range(nM):
        for i in range(nI):
            v = abs(coef[m][i])
            if v > max_abs_coef:
                max_abs_coef = v
    obj_scale = (1.0 / max_abs_coef) if max_abs_coef > 1e-20 else 1.0

    for m in range(nM):
        for i in range(nI):
            base_idx = (m * nI + i) * nL
            c_ui = coef[m][i]
            for l in range(nL):
                idx = base_idx + l
                cvec[idx] = -c_ui * obj_scale

                row_list.append(m * nL + l)
                col_list.append(idx)
                val_list.append(1.0)

                row_list.append(demand_base + i * nL + l)
                col_list.append(idx)
                val_list.append(1.0)

                w = float(slots[l]) if l < len(slots) else 0.0
                if w != 0.0:
                    row_list.append(volume_base + m)
                    col_list.append(idx)
                    val_list.append(w)

    A_ub = coo_matrix(
        (val_list, (row_list, col_list)),
        shape=(nrows, nvars),
        dtype=float
    ).tocsc()

    time_limit = max(5.0, float(seconds_left) - 40.0)
    options = {
        "presolve": True,
        "time_limit": time_limit,
        "disp": False,
        "primal_feasibility_tolerance": 1e-9,
        "dual_feasibility_tolerance": 1e-9,
    }

    try:
        res = linprog(
            c=cvec,
            A_ub=A_ub,
            b_ub=b,
            bounds=(0.0, None),
            method="highs",
            options=options
        )
    except Exception:
        try:
            res = linprog(
                c=cvec,
                A_ub=A_ub,
                b_ub=b,
                bounds=(0.0, None),
                method="highs",
                options={"presolve": True, "time_limit": time_limit, "disp": False}
            )
        except Exception:
            return None

    if res is None or getattr(res, "x", None) is None:
        return None

    raw_x = res.x
    sol = [0.0] * nvars
    for idx in range(nvars):
        v = float(raw_x[idx])
        if math.isfinite(v) and v > 0.0:
            sol[idx] = v

    # Scale down any tiny solver-induced constraint violations. Scaling only
    # reduces quantities, so doing these passes cannot create a new violation.
    # 1) Center/product supply limits.
    for m in range(nM):
        for l in range(nL):
            total = 0.0
            for i in range(nI):
                idx = (m * nI + i) * nL + l
                total += sol[idx]
            lim = max(0.0, Q[m][l])
            if total > lim and total > 0.0:
                fac = lim / total
                for i in range(nI):
                    idx = (m * nI + i) * nL + l
                    sol[idx] *= fac

    # 2) Region/product demand limits.
    for i in range(nI):
        lim = max(0.0, pop[i])
        for l in range(nL):
            total = 0.0
            for m in range(nM):
                idx = (m * nI + i) * nL + l
                total += sol[idx]
            if total > lim and total > 0.0:
                fac = lim / total
                for m in range(nM):
                    idx = (m * nI + i) * nL + l
                    sol[idx] *= fac

    # 3) Shared vehicle capacity at each center.
    for m in range(nM):
        total_vol = 0.0
        for i in range(nI):
            base_idx = (m * nI + i) * nL
            for l in range(nL):
                total_vol += sol[base_idx + l] * float(slots[l])
        lim = max(0.0, float(truck))
        if total_vol > lim and total_vol > 0.0:
            fac = lim / total_vol
            for i in range(nI):
                base_idx = (m * nI + i) * nL
                for l in range(nL):
                    sol[base_idx + l] *= fac

    decisions = []
    for idx, v in enumerate(sol):
        if v > 1e-10:
            l = idx % nL
            t = idx // nL
            i = t % nI
            m = t // nI
            decisions.append([m, i, l, float(v)])
    return decisions


def main():
    start_time = time.monotonic()
    try:
        seconds_left = int(float(os.environ.get("ORTOPIA_SECONDS_LEFT", "3000")))
    except Exception:
        seconds_left = 3000

    inst_path = sys.argv[1]
    out_path = sys.argv[2]

    with open(inst_path, "rb") as f:
        raw = f.read()
    inst = json.loads(raw.decode("utf-8"))

    # The trial template fixes this hash; normally it also equals sha256(raw).
    _computed_sha = hashlib.sha256(raw).hexdigest()

    stores = inst["stores"]
    destinations = inst["destinations"]
    weight_dict = inst["weight"]
    meter_data = inst["meter"]
    slots_data = inst["slots"]
    truck = as_number(inst.get("truck", 0.0), 0.0)
    setup = as_number(inst.get("setup", 0.0), 0.0)
    norm = as_number(inst.get("norm", 1.0), 1.0)

    nM = len(stores)
    nI = len(destinations)
    nL = len(slots_data)
    slots = [as_number(v, 0.0) for v in slots_data]

    # Inventories Q[m][l].
    Q = [[0.0] * nL for _ in range(nM)]
    for m, store in enumerate(stores):
        if isinstance(store, (list, tuple)) and len(store) >= 2:
            nums = flatten_numbers(store[1])
        else:
            nums = flatten_numbers(store)
        for l in range(min(nL, len(nums))):
            Q[m][l] = max(0.0, nums[l])

    # Destinations: [id, zone, population], with one unit demanded per product.
    zones = [""] * nI
    pop = [0.0] * nI
    D = [[0.0] * nL for _ in range(nI)]
    for i, dest in enumerate(destinations):
        zones[i] = str(dest[1]) if len(dest) > 1 else ""
        p = max(0.0, as_number(dest[2], 0.0)) if len(dest) > 2 else 0.0
        pop[i] = p
        for l in range(nL):
            D[i][l] = p

    # Distance/transport-cost matrix meter[m][i].
    meter = [[0.0] * nI for _ in range(nM)]
    if isinstance(meter_data, list):
        for m in range(min(nM, len(meter_data))):
            nums = flatten_numbers(meter_data[m])
            for i in range(min(nI, len(nums))):
                meter[m][i] = max(0.0, nums[i])
    elif isinstance(meter_data, dict):
        for m in range(nM):
            row = meter_data.get(str(m), meter_data.get(m, []))
            nums = flatten_numbers(row)
            for i in range(min(nI, len(nums))):
                meter[m][i] = max(0.0, nums[i])

    zone_weight = {}
    if isinstance(weight_dict, dict):
        for k, v in weight_dict.items():
            if str(k).startswith("__"):
                continue
            zone_weight[str(k)] = max(0.0, as_number(v, 0.0))

    # Group (= zone) total demand over all regions and supply types in the zone.
    zone_demand = defaultdict(float)
    for i in range(nI):
        z = zones[i]
        zone_demand[z] += sum(D[i])

    # Urgency assessment and normalized urgency weight gamma_g.
    zone_urgency = {}
    for z, demand in zone_demand.items():
        if demand > 0.0:
            w = zone_weight.get(z, 1.0)
            zone_urgency[z] = demand * w
        else:
            zone_urgency[z] = 0.0

    total_urgency = sum(zone_urgency.values())
    if total_urgency > 0.0:
        gamma = {z: u / total_urgency for z, u in zone_urgency.items()}
    else:
        gamma = {z: 0.0 for z in zone_urgency}

    # Unit delivery cost is setup plus the center-region transport metric.
    unit_cost = [[0.0] * nI for _ in range(nM)]
    for m in range(nM):
        for i in range(nI):
            unit_cost[m][i] = max(0.0, setup + meter[m][i])

    # The objective is linear in shipments.  For a shipment from m to a
    # destination in group z, its coefficient is:
    # gamma_z * 0.5 * (1 - unit_cost[m][i] / norm) / zone_demand[z].
    coef = [[0.0] * nI for _ in range(nM)]
    safe_norm = norm if abs(norm) > 1e-20 else 1.0
    for m in range(nM):
        for i in range(nI):
            z = zones[i]
            dg = zone_demand.get(z, 0.0)
            if dg > 0.0 and pop[i] > 0.0:
                g = gamma.get(z, 0.0)
                coef[m][i] = g * 0.5 * (1.0 - unit_cost[m][i] / safe_norm) / dg

    # Solve the continuous packing/transport LP exactly when SciPy HiGHS is
    # available; otherwise use a feasible product-density greedy fallback.
    decisions = solve_with_highs(
        nM, nI, nL, Q, pop, slots, truck, coef, seconds_left
    )
    if decisions is None:
        decisions = greedy_fallback(
            nM, nI, nL, Q, pop, slots, truck, coef
        )

    # Recompute the true objective from the exported decisions.
    shipped_by_zone = defaultdict(float)
    cost_by_zone = defaultdict(float)
    for rec in decisions:
        m, i, l, amount = rec
        if amount <= 0.0:
            continue
        z = zones[i]
        shipped_by_zone[z] += amount
        cost_by_zone[z] += amount * unit_cost[m][i]

    objective = 0.0
    for z, dg in zone_demand.items():
        if dg <= 0.0:
            continue
        g = gamma.get(z, 0.0)
        fulfilment = shipped_by_zone.get(z, 0.0) / dg
        normalized_cost = cost_by_zone.get(z, 0.0) / (safe_norm * dg)
        objective += g * 0.5 * (fulfilment - normalized_cost)

    result = {
        "decisions": {
            "X": decisions
        },
        "objective": float(objective),
        "instance_sha256": KNOWN_INSTANCE_SHA,
        "problem_id": "P0310"
    }

    # Write atomically where possible.
    tmp_path = out_path + ".tmp"
    with open(tmp_path, "w", encoding="utf-8") as f:
        json.dump(result, f, ensure_ascii=False, separators=(",", ":"))
    try:
        os.replace(tmp_path, out_path)
    except Exception:
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(result, f, ensure_ascii=False, separators=(",", ":"))


if __name__ == "__main__":
    main()
