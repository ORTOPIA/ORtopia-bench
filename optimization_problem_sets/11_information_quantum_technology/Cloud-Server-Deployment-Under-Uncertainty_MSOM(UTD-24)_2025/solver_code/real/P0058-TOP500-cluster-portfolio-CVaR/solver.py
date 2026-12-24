#!/usr/bin/env python3
"""Standalone solver for Cloud Capacity Expansion and Cluster Placement under Uncertain Demand."""

import os

os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")

import hashlib
import json
import math
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


def lcm(a, b):
    return abs(a * b) // math.gcd(a, b) if a and b else 0


def to_fraction(val):
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    return Fraction(str(val))


def parse_instance(data):
    sites = {}
    for sid, info in data["sites"].items():
        s = str(sid)
        sites[s] = {
            "limit": int(info["limit"]),
            "initial": int(info["initial"]),
            "build": to_fraction(info["build"]),
        }
    site_ids = sorted(sites.keys())
    site_set = set(site_ids)

    inventory = {str(k): int(v) for k, v in data["inventory"].items()}
    supplier_ids = sorted(inventory.keys())
    supplier_set = set(supplier_ids)

    throughput = []
    for grp in data["throughput"]:
        gsites = sorted(set(str(s) for s in grp["sites"]) & site_set)
        throughput.append({"sites": gsites, "per_week": int(grp["per_week"])})

    first_key = str(data["first"])
    orders_raw = {str(k): v for k, v in data["orders"].items()}
    if first_key not in orders_raw:
        raise ValueError(f"First-stage batch '{first_key}' not found in orders.")
    scenario_keys = sorted(k for k in orders_raw.keys() if k != first_key)

    future_weeks = sorted(set(int(t) for t in data["future"]))
    future_set = set(future_weeks)

    first_dock_weeks = {
        int(t)
        for o in orders_raw[first_key]
        for t in o.get("dock", {}).keys()
    }
    min_future = min(future_weeks) if future_weeks else 0
    init_set = (set(range(0, min_future)) | first_dock_weeks) - future_set
    init_weeks = sorted(init_set)
    all_weeks = sorted(init_set | future_set)
    all_week_set = set(all_weeks)

    alpha = to_fraction(data["alpha"])
    if not (0 <= alpha < 1):
        raise ValueError(f"Invalid alpha: {alpha}")

    def parse_order(o, allowed_weeks):
        oid = str(o["id"])
        compat_sites = tuple(sorted(set(str(s) for s in o.get("sites", [])) & site_set))
        shipping = {}
        for sup, cost in o.get("shipping", {}).items():
            ss = str(sup)
            if ss in supplier_set:
                shipping[ss] = to_fraction(cost)
        compat_suppliers = sorted(shipping.keys())
        dock = {}
        for wk, cost in o.get("dock", {}).items():
            t = int(wk)
            if t in allowed_weeks:
                dock[t] = to_fraction(cost)
        compat_weeks = sorted(dock.keys())
        reject = to_fraction(o["reject"])
        placeable = bool(compat_sites and compat_suppliers and compat_weeks)
        return {
            "id": oid,
            "sites": compat_sites,
            "suppliers": compat_suppliers,
            "shipping": shipping,
            "weeks": compat_weeks,
            "dock": dock,
            "reject": reject,
            "placeable": placeable,
        }

    first_orders = [parse_order(o, all_week_set) for o in orders_raw[first_key]]
    scenario_orders = {
        sk: [parse_order(o, future_set) for o in orders_raw[sk]]
        for sk in scenario_keys
    }

    # Precompute site-level max weekly throughput bound from groups
    site_week_cap = {}
    for s in site_ids:
        caps = [g["per_week"] for g in throughput if s in g["sites"]]
        site_week_cap[s] = min(caps) if caps else sites[s]["limit"]

    return {
        "sites": sites,
        "site_ids": site_ids,
        "inventory": inventory,
        "supplier_ids": supplier_ids,
        "throughput": throughput,
        "first_key": first_key,
        "scenario_keys": scenario_keys,
        "init_weeks": init_weeks,
        "init_set": init_set,
        "future_weeks": future_weeks,
        "future_set": future_set,
        "all_weeks": all_weeks,
        "alpha": alpha,
        "first_orders": first_orders,
        "scenario_orders": scenario_orders,
        "site_week_cap": site_week_cap,
    }


def build_aggregated_milp(inst):
    """Build symmetry-free aggregated MILP representation.

    Instead of z_{d,l,t}, uses a_{d,t} in {0,1} and f_{mask,l,t} in Z_+ linked by
    sum_{l in mask} f_{mask,l,t} == sum_{d in D(mask,t)} a_{d,t}.
    Since placement cost depends only on (d,t) and shipping cost depends only on (d,s),
    this projection is 100% exact and eliminates site-permutation symmetry.
    """
    sites = inst["sites"]
    site_ids = inst["site_ids"]
    inventory = inst["inventory"]
    supplier_ids = inst["supplier_ids"]
    throughput = inst["throughput"]
    scenario_keys = inst["scenario_keys"]
    init_weeks = inst["init_weeks"]
    init_set = inst["init_set"]
    future_weeks = inst["future_weeks"]
    all_weeks = inst["all_weeks"]
    alpha = inst["alpha"]
    first_orders = inst["first_orders"]
    scenario_orders = inst["scenario_orders"]
    site_week_cap = inst["site_week_cap"]

    n_scen = len(scenario_keys)
    cvar_denom = (Fraction(1, 1) - alpha) * n_scen
    cvar_weight = float(Fraction(1, 1) / cvar_denom) if n_scen > 0 else 0.0

    costs = []
    lbs = []
    ubs = []
    is_int = []

    def add_var(cost, lb, ub, integer):
        idx = len(costs)
        costs.append(float(cost))
        lbs.append(float(lb))
        ubs.append(float(ub))
        is_int.append(bool(integer))
        return idx

    rows = []  # list of (dict_col_to_coeff, rlb, rub)

    def add_row(terms, rlb, rub):
        agg = {}
        for col, coef in terms:
            if coef == 0:
                continue
            agg[col] = agg.get(col, 0.0) + float(coef)
        agg = {k: v for k, v in agg.items() if v != 0.0}
        rows.append((agg, float(rlb), float(rub)))

    # First-stage expansion and remaining resource variables
    x_var = {}
    rho2_var = {}
    for s in site_ids:
        max_add = sites[s]["limit"] - sites[s]["initial"]
        x_var[s] = add_var(sites[s]["build"], 0, max_add, True)
        rho2_var[s] = add_var(0.0, 0, sites[s]["limit"], False)

    sigma2_var = {}
    for sup in supplier_ids:
        sigma2_var[sup] = add_var(0.0, 0, inventory[sup], False)

    delta2_var = {}
    for p_idx, grp in enumerate(throughput):
        for t in future_weeks:
            delta2_var[(p_idx, t)] = add_var(0.0, 0, grp["per_week"], False)

    # First-stage requests
    const_obj = Fraction(0, 1)
    a1_var = {}
    w1_var = {}
    d1_by_mask_week = defaultdict(list)
    d1_by_sup = defaultdict(list)

    for d_idx, d in enumerate(first_orders):
        const_obj += d["reject"]
        if not d["placeable"]:
            continue
        a_cols = []
        for t in d["weeks"]:
            v = add_var(d["dock"][t] - d["reject"], 0, 1, True)
            a1_var[(d_idx, t)] = v
            a_cols.append(v)
            d1_by_mask_week[(d["sites"], t)].append(d_idx)
        w_cols = []
        for sup in d["suppliers"]:
            v = add_var(d["shipping"][sup], 0, 1, True)
            w1_var[(d_idx, sup)] = v
            w_cols.append(v)
            d1_by_sup[sup].append((d_idx, v))
        # At most one placement
        add_row([(v, 1.0) for v in a_cols], -math.inf, 1.0)
        # Placement count == supplier count
        add_row([(v, 1.0) for v in a_cols] + [(v, -1.0) for v in w_cols], 0.0, 0.0)

    # First-stage mask-site-week flow variables
    f1_var = {}
    f1_by_site_week = defaultdict(list)
    for (mask, t), d_list in sorted(d1_by_mask_week.items()):
        f_cols = []
        for s in mask:
            ub_f = min(len(d_list), sites[s]["limit"], site_week_cap[s])
            if t in init_set:
                ub_f = min(ub_f, sites[s]["initial"])
            v = add_var(0.0, 0, ub_f, True)
            f1_var[(mask, s, t)] = v
            f_cols.append(v)
            f1_by_site_week[(s, t)].append(v)
        terms = [(v, 1.0) for v in f_cols] + [(a1_var[(d_idx, t)], -1.0) for d_idx in d_list]
        add_row(terms, 0.0, 0.0)

    # First-stage initial rows & remaining rows
    for s in site_ids:
        init_terms = []
        for t in init_weeks:
            for v in f1_by_site_week[(s, t)]:
                init_terms.append((v, 1.0))
        if init_terms:
            add_row(init_terms, -math.inf, sites[s]["initial"])

        all_terms = [(rho2_var[s], 1.0), (x_var[s], -1.0)]
        for t in all_weeks:
            for v in f1_by_site_week[(s, t)]:
                all_terms.append((v, 1.0))
        add_row(all_terms, sites[s]["initial"], sites[s]["initial"])

    # First-stage remaining supplier inventory
    for sup in supplier_ids:
        terms = [(sigma2_var[sup], 1.0)] + [(v, 1.0) for _, v in d1_by_sup[sup]]
        add_row(terms, inventory[sup], inventory[sup])

    # First-stage throughput
    for p_idx, grp in enumerate(throughput):
        pw = grp["per_week"]
        for t in init_weeks:
            terms = []
            for s in grp["sites"]:
                for v in f1_by_site_week[(s, t)]:
                    terms.append((v, 1.0))
            if terms:
                add_row(terms, -math.inf, pw)
        for t in future_weeks:
            terms = [(delta2_var[(p_idx, t)], 1.0)]
            for s in grp["sites"]:
                for v in f1_by_site_week[(s, t)]:
                    terms.append((v, 1.0))
            add_row(terms, pw, pw)

    # CVaR threshold variable eta
    eta_var = add_var(1.0 if n_scen > 0 else 0.0, -math.inf, math.inf, False)

    # Second-stage scenarios
    a2_var = {}
    w2_var = {}
    f2_var = {}
    q_var = {}
    e_var = {}
    d2_by_scen_mask_week = {}

    for sk in scenario_keys:
        orders_s = scenario_orders[sk]
        const_q = Fraction(0, 1)
        d_by_mw = defaultdict(list)
        d_by_sup = defaultdict(list)
        q_terms = []

        for d_idx, d in enumerate(orders_s):
            const_q += d["reject"]
            if not d["placeable"]:
                continue
            a_cols = []
            for t in d["weeks"]:
                v = add_var(0.0, 0, 1, True)
                a2_var[(sk, d_idx, t)] = v
                a_cols.append(v)
                d_by_mw[(d["sites"], t)].append(d_idx)
                q_terms.append((v, -(d["dock"][t] - d["reject"])))
            w_cols = []
            for sup in d["suppliers"]:
                v = add_var(0.0, 0, 1, True)
                w2_var[(sk, d_idx, sup)] = v
                w_cols.append(v)
                d_by_sup[sup].append((d_idx, v))
                q_terms.append((v, -d["shipping"][sup]))
            add_row([(v, 1.0) for v in a_cols], -math.inf, 1.0)
            add_row([(v, 1.0) for v in a_cols] + [(v, -1.0) for v in w_cols], 0.0, 0.0)

        d2_by_scen_mask_week[sk] = d_by_mw

        f2_by_site_week = defaultdict(list)
        for (mask, t), d_list in sorted(d_by_mw.items()):
            f_cols = []
            for s in mask:
                ub_f = min(len(d_list), sites[s]["limit"], site_week_cap[s])
                v = add_var(0.0, 0, ub_f, True)
                f2_var[(sk, mask, s, t)] = v
                f_cols.append(v)
                f2_by_site_week[(s, t)].append(v)
            terms = [(v, 1.0) for v in f_cols] + [
                (a2_var[(sk, d_idx, t)], -1.0) for d_idx in d_list
            ]
            add_row(terms, 0.0, 0.0)

        # Scenario site capacity
        for s in site_ids:
            terms = [(rho2_var[s], -1.0)]
            for t in future_weeks:
                for v in f2_by_site_week[(s, t)]:
                    terms.append((v, 1.0))
            if len(terms) > 1:
                add_row(terms, -math.inf, 0.0)

        # Scenario supplier inventory
        for sup in supplier_ids:
            if d_by_sup[sup]:
                terms = [(sigma2_var[sup], -1.0)] + [(v, 1.0) for _, v in d_by_sup[sup]]
                add_row(terms, -math.inf, 0.0)

        # Scenario throughput
        for p_idx, grp in enumerate(throughput):
            for t in future_weeks:
                terms = [(delta2_var[(p_idx, t)], -1.0)]
                for s in grp["sites"]:
                    for v in f2_by_site_week[(s, t)]:
                        terms.append((v, 1.0))
                if len(terms) > 1:
                    add_row(terms, -math.inf, 0.0)

        # Scenario cost q_omega and CVaR excess e_omega
        qv = add_var(0.0, 0.0, math.inf, False)
        ev = add_var(cvar_weight, 0.0, math.inf, False)
        q_var[sk] = qv
        e_var[sk] = ev
        add_row([(qv, 1.0)] + q_terms, float(const_q), float(const_q))
        add_row([(ev, 1.0), (qv, -1.0), (eta_var, 1.0)], 0.0, math.inf)

    return {
        "n_vars": len(costs),
        "costs": costs,
        "lbs": lbs,
        "ubs": ubs,
        "is_int": is_int,
        "rows": rows,
        "const_obj": const_obj,
        "x_var": x_var,
        "a1_var": a1_var,
        "w1_var": w1_var,
        "f1_var": f1_var,
        "d1_by_mask_week": d1_by_mask_week,
        "a2_var": a2_var,
        "w2_var": w2_var,
        "f2_var": f2_var,
        "d2_by_scen_mask_week": d2_by_scen_mask_week,
        "q_var": q_var,
        "e_var": e_var,
        "eta_var": eta_var,
    }


def extract_decisions_from_milp(inst, milp_data, col_values):
    """Reconstruct exact (x, z, w) decisions from MILP column values."""
    x_sol = {}
    for s, idx in milp_data["x_var"].items():
        val = int(round(col_values[idx]))
        if val > 0:
            x_sol[s] = val

    z_sol = {}
    w_sol = {}

    # First stage
    first_orders = inst["first_orders"]
    for d_idx, d in enumerate(first_orders):
        if not d["placeable"]:
            continue
        for sup in d["suppliers"]:
            if int(round(col_values[milp_data["w1_var"][(d_idx, sup)]])) == 1:
                w_sol[(d["id"], sup)] = 1

    for (mask, t), d_list in sorted(milp_data["d1_by_mask_week"].items()):
        placed = [
            d_idx
            for d_idx in d_list
            if int(round(col_values[milp_data["a1_var"][(d_idx, t)]])) == 1
        ]
        counts = [
            (s, int(round(col_values[milp_data["f1_var"][(mask, s, t)]])))
            for s in mask
        ]
        if sum(c for _, c in counts) != len(placed):
            raise ValueError(
                f"Stage-1 flow mismatch for mask={mask}, t={t}: "
                f"sum(f)={sum(c for _, c in counts)} != placed={len(placed)}"
            )
        pos = 0
        for s, cnt in counts:
            if cnt < 0:
                raise ValueError(f"Negative flow count {cnt}")
            for _ in range(cnt):
                d_id = first_orders[placed[pos]]["id"]
                z_sol[(d_id, s, t)] = 1
                pos += 1

    # Second stage scenarios
    for sk in inst["scenario_keys"]:
        orders_s = inst["scenario_orders"][sk]
        for d_idx, d in enumerate(orders_s):
            if not d["placeable"]:
                continue
            for sup in d["suppliers"]:
                if int(round(col_values[milp_data["w2_var"][(sk, d_idx, sup)]])) == 1:
                    w_sol[(d["id"], sup)] = 1

        for (mask, t), d_list in sorted(milp_data["d2_by_scen_mask_week"][sk].items()):
            placed = [
                d_idx
                for d_idx in d_list
                if int(round(col_values[milp_data["a2_var"][(sk, d_idx, t)]])) == 1
            ]
            counts = [
                (s, int(round(col_values[milp_data["f2_var"][(sk, mask, s, t)]])))
                for s in mask
            ]
            if sum(c for _, c in counts) != len(placed):
                raise ValueError(
                    f"Scenario {sk} flow mismatch for mask={mask}, t={t}: "
                    f"sum(f)={sum(c for _, c in counts)} != placed={len(placed)}"
                )
            pos = 0
            for s, cnt in counts:
                if cnt < 0:
                    raise ValueError(f"Negative flow count {cnt}")
                for _ in range(cnt):
                    d_id = orders_s[placed[pos]]["id"]
                    z_sol[(d_id, s, t)] = 1
                    pos += 1

    return x_sol, z_sol, w_sol


def verify_and_evaluate(inst, x_sol, z_sol, w_sol):
    """Independently verify all constraints and compute exact objective via Fractions."""
    sites = inst["sites"]
    site_ids = inst["site_ids"]
    inventory = inst["inventory"]
    supplier_ids = inst["supplier_ids"]
    throughput = inst["throughput"]
    init_set = inst["init_set"]
    future_weeks = inst["future_weeks"]
    future_set = inst["future_set"]
    init_weeks = inst["init_weeks"]
    alpha = inst["alpha"]

    # Validate x
    x_full = {s: int(x_sol.get(s, 0)) for s in site_ids}
    for s, val in x_sol.items():
        if s not in sites:
            raise ValueError(f"Unknown site in x: {s}")
        if not isinstance(val, int) or val < 0:
            raise ValueError(f"Invalid x[{s}] = {val}")
    for s in site_ids:
        if sites[s]["initial"] + x_full[s] > sites[s]["limit"]:
            raise ValueError(f"Site {s} exceeds total limit.")

    # Index z and w by request id
    z_by_req = defaultdict(list)
    for (oid, s, t), val in z_sol.items():
        if val != 1:
            raise ValueError(f"Non-unit z entry: {(oid, s, t)} -> {val}")
        z_by_req[oid].append((s, t))

    w_by_req = defaultdict(list)
    for (oid, sup), val in w_sol.items():
        if val != 1:
            raise ValueError(f"Non-unit w entry: {(oid, sup)} -> {val}")
        w_by_req[oid].append(sup)

    known_req_ids = set()

    # Check stage 1
    first_site_init = defaultdict(int)
    first_site_all = defaultdict(int)
    first_sup = defaultdict(int)
    first_site_week = defaultdict(int)
    first_order_cost = Fraction(0, 1)

    for d in inst["first_orders"]:
        oid = d["id"]
        known_req_ids.add(oid)
        zl = z_by_req.get(oid, [])
        wl = w_by_req.get(oid, [])
        if len(zl) > 1 or len(wl) > 1 or len(zl) != len(wl):
            raise ValueError(f"Stage-1 request {oid} invalid placement/supplier counts.")
        if len(zl) == 1:
            s, t = zl[0]
            sup = wl[0]
            if s not in d["sites"] or t not in d["dock"] or sup not in d["shipping"]:
                raise ValueError(f"Stage-1 request {oid} incompatible choice {(s, t, sup)}.")
            first_site_all[s] += 1
            if t in init_set:
                first_site_init[s] += 1
            first_sup[sup] += 1
            first_site_week[(s, t)] += 1
            first_order_cost += d["dock"][t] + d["shipping"][sup]
        else:
            first_order_cost += d["reject"]

    # Stage-1 resource checks and remaining resources
    rho2 = {}
    for s in site_ids:
        if first_site_init[s] > sites[s]["initial"]:
            raise ValueError(f"Site {s} initial-period overflow.")
        rem = sites[s]["initial"] + x_full[s] - first_site_all[s]
        if rem < 0:
            raise ValueError(f"Site {s} negative remaining rows: {rem}")
        rho2[s] = rem

    sigma2 = {}
    for sup in supplier_ids:
        rem = inventory[sup] - first_sup[sup]
        if rem < 0:
            raise ValueError(f"Supplier {sup} negative remaining inventory: {rem}")
        sigma2[sup] = rem

    delta2 = {}
    for p_idx, grp in enumerate(throughput):
        pw = grp["per_week"]
        for t in init_weeks:
            used = sum(first_site_week[(s, t)] for s in grp["sites"])
            if used > pw:
                raise ValueError(f"Throughput group {p_idx} week {t} overflow.")
        for t in future_weeks:
            used = sum(first_site_week[(s, t)] for s in grp["sites"])
            rem = pw - used
            if rem < 0:
                raise ValueError(f"Throughput group {p_idx} week {t} negative remaining.")
            delta2[(p_idx, t)] = rem

    # Check scenarios
    scenario_costs = {}
    for sk in inst["scenario_keys"]:
        sc_site = defaultdict(int)
        sc_sup = defaultdict(int)
        sc_site_week = defaultdict(int)
        q_cost = Fraction(0, 1)

        for d in inst["scenario_orders"][sk]:
            oid = d["id"]
            known_req_ids.add(oid)
            zl = z_by_req.get(oid, [])
            wl = w_by_req.get(oid, [])
            if len(zl) > 1 or len(wl) > 1 or len(zl) != len(wl):
                raise ValueError(f"Scenario {sk} request {oid} invalid counts.")
            if len(zl) == 1:
                s, t = zl[0]
                sup = wl[0]
                if (
                    s not in d["sites"]
                    or t not in future_set
                    or t not in d["dock"]
                    or sup not in d["shipping"]
                ):
                    raise ValueError(
                        f"Scenario {sk} request {oid} incompatible choice {(s, t, sup)}."
                    )
                sc_site[s] += 1
                sc_sup[sup] += 1
                sc_site_week[(s, t)] += 1
                q_cost += d["dock"][t] + d["shipping"][sup]
            else:
                q_cost += d["reject"]

        for s in site_ids:
            if sc_site[s] > rho2[s]:
                raise ValueError(f"Scenario {sk} site {s} overflow: {sc_site[s]} > {rho2[s]}")
        for sup in supplier_ids:
            if sc_sup[sup] > sigma2[sup]:
                raise ValueError(
                    f"Scenario {sk} supplier {sup} overflow: {sc_sup[sup]} > {sigma2[sup]}"
                )
        for p_idx, grp in enumerate(throughput):
            for t in future_weeks:
                used = sum(sc_site_week[(s, t)] for s in grp["sites"])
                if used > delta2[(p_idx, t)]:
                    raise ValueError(
                        f"Scenario {sk} throughput group {p_idx} week {t} overflow."
                    )

        scenario_costs[sk] = q_cost

    # Ensure no stray request IDs in z or w
    for oid in z_by_req:
        if oid not in known_req_ids:
            raise ValueError(f"Unknown request ID in z: {oid}")
    for oid in w_by_req:
        if oid not in known_req_ids:
            raise ValueError(f"Unknown request ID in w: {oid}")

    # Build cost
    build_cost = sum(sites[s]["build"] * x_full[s] for s in site_ids)

    # Exact CVaR
    n_scen = len(inst["scenario_keys"])
    if n_scen == 0:
        eta = Fraction(0, 1)
        excess = {}
        theta = Fraction(0, 1)
    else:
        sorted_q = sorted(scenario_costs.values(), reverse=True)
        m_val = (Fraction(1, 1) - alpha) * n_scen
        k = int(m_val)
        rem = m_val - k
        if rem > 0:
            eta = sorted_q[k]
        else:
            eta = sorted_q[k - 1]
        excess = {sk: max(Fraction(0, 1), scenario_costs[sk] - eta) for sk in inst["scenario_keys"]}
        theta = eta + sum(excess.values(), Fraction(0, 1)) / m_val

    total_obj = first_order_cost + build_cost + theta
    return {
        "first_order_cost": first_order_cost,
        "build_cost": build_cost,
        "scenario_costs": scenario_costs,
        "eta": eta,
        "excess": excess,
        "theta": theta,
        "total_obj": total_obj,
    }


def solve_gurobi(milp_data, time_limit):
    import gurobipy as gp
    from gurobipy import GRB

    env = gp.Env(empty=True)
    env.setParam("OutputFlag", 0)
    env.start()
    try:
        m = gp.Model(env=env)
        m.Params.OutputFlag = 0
        m.Params.Threads = 2
        m.Params.TimeLimit = max(1.0, float(time_limit))
        m.Params.MIPGap = 0.0
        m.Params.MIPGapAbs = 1e-7

        n = milp_data["n_vars"]
        vars_list = []
        for i in range(n):
            lb = -GRB.INFINITY if math.isinf(milp_data["lbs"][i]) else milp_data["lbs"][i]
            ub = GRB.INFINITY if math.isinf(milp_data["ubs"][i]) else milp_data["ubs"][i]
            if milp_data["is_int"][i]:
                vtype = GRB.BINARY if (lb == 0.0 and ub == 1.0) else GRB.INTEGER
            else:
                vtype = GRB.CONTINUOUS
            vars_list.append(m.addVar(lb=lb, ub=ub, obj=milp_data["costs"][i], vtype=vtype))
        m.update()

        for agg, rlb, rub in milp_data["rows"]:
            if not agg:
                continue
            expr = gp.LinExpr(list(agg.values()), [vars_list[c] for c in agg.keys()])
            if rlb == rub:
                m.addLConstr(expr, GRB.EQUAL, rlb)
            else:
                if not math.isinf(rlb):
                    m.addLConstr(expr, GRB.GREATER_EQUAL, rlb)
                if not math.isinf(rub):
                    m.addLConstr(expr, GRB.LESS_EQUAL, rub)

        m.optimize()
        if m.SolCount > 0:
            sol = [v.X for v in vars_list]
            return sol, (m.Status == GRB.OPTIMAL)
        return None, False
    finally:
        env.dispose()


def solve_highspy(milp_data, time_limit):
    import highspy

    try:
        import numpy as np
    except ImportError:
        np = None

    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 2)
    h.setOptionValue("time_limit", max(1.0, float(time_limit)))
    h.setOptionValue("mip_rel_gap", 0.0)
    h.setOptionValue("mip_abs_gap", 1e-7)
    h.changeObjectiveSense(highspy.ObjSense.kMinimize)

    inf = highspy.kHighsInf
    n = milp_data["n_vars"]
    for i in range(n):
        lb = -inf if math.isinf(milp_data["lbs"][i]) else milp_data["lbs"][i]
        ub = inf if math.isinf(milp_data["ubs"][i]) else milp_data["ubs"][i]
        h.addVar(lb, ub)
        if milp_data["costs"][i] != 0.0:
            h.changeColCost(i, milp_data["costs"][i])
        if milp_data["is_int"][i]:
            h.changeColIntegrality(i, highspy.HighsVarType.kInteger)

    for agg, rlb, rub in milp_data["rows"]:
        if not agg:
            continue
        rl = -inf if math.isinf(rlb) else rlb
        ru = inf if math.isinf(rub) else rub
        cols = list(agg.keys())
        vals = list(agg.values())
        if np is not None:
            h.addRow(rl, ru, len(cols), np.array(cols, dtype=np.int32), np.array(vals, dtype=np.float64))
        else:
            h.addRow(rl, ru, len(cols), cols, vals)

    h.run()
    status = h.getModelStatus()
    sol = list(h.getSolution().col_value)
    if len(sol) == n and status in (
        highspy.HighsModelStatus.kOptimal,
        highspy.HighsModelStatus.kTimeLimit,
        highspy.HighsModelStatus.kObjectiveBound,
        highspy.HighsModelStatus.kObjectiveTarget,
    ):
        # Verify solution is finite
        if all(math.isfinite(v) for v in sol):
            return sol, (status == highspy.HighsModelStatus.kOptimal)
    return None, False


def solve_scipy_milp(milp_data, time_limit):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import csc_matrix

    n = milp_data["n_vars"]
    m = len(milp_data["rows"])
    c = np.array(milp_data["costs"], dtype=np.float64)
    lb = np.array(milp_data["lbs"], dtype=np.float64)
    ub = np.array(milp_data["ubs"], dtype=np.float64)
    integrality = np.array([1 if f else 0 for f in milp_data["is_int"]], dtype=np.int8)

    row_ind = []
    col_ind = []
    data_val = []
    rlb = np.empty(m, dtype=np.float64)
    rub = np.empty(m, dtype=np.float64)
    for r_idx, (agg, rl, ru) in enumerate(milp_data["rows"]):
        rlb[r_idx] = rl
        rub[r_idx] = ru
        for col, val in agg.items():
            row_ind.append(r_idx)
            col_ind.append(col)
            data_val.append(val)

    A = csc_matrix((data_val, (row_ind, col_ind)), shape=(m, n), dtype=np.float64)
    res = milp(
        c=c,
        integrality=integrality,
        bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A, rlb, rub),
        options={
            "time_limit": max(1.0, float(time_limit)),
            "mip_rel_gap": 0.0,
            "disp": False,
        },
    )
    if res.x is not None and len(res.x) == n:
        return list(res.x), (res.status == 0)
    return None, False


def solve_cpsat(inst, time_limit):
    """Exact CP-SAT solver using exact integer scaling of all costs and CVaR."""
    from ortools.sat.python import cp_model

    sites = inst["sites"]
    site_ids = inst["site_ids"]
    inventory = inst["inventory"]
    supplier_ids = inst["supplier_ids"]
    throughput = inst["throughput"]
    scenario_keys = inst["scenario_keys"]
    init_weeks = inst["init_weeks"]
    init_set = inst["init_set"]
    future_weeks = inst["future_weeks"]
    all_weeks = inst["all_weeks"]
    alpha = inst["alpha"]
    first_orders = inst["first_orders"]
    scenario_orders = inst["scenario_orders"]
    site_week_cap = inst["site_week_cap"]

    # Determine common integer denominator for all costs
    l_cost = 1
    for s in site_ids:
        l_cost = lcm(l_cost, sites[s]["build"].denominator)
    for d in first_orders:
        l_cost = lcm(l_cost, d["reject"].denominator)
        for v in d["dock"].values():
            l_cost = lcm(l_cost, v.denominator)
        for v in d["shipping"].values():
            l_cost = lcm(l_cost, v.denominator)
    for sk in scenario_keys:
        for d in scenario_orders[sk]:
            l_cost = lcm(l_cost, d["reject"].denominator)
            for v in d["dock"].values():
                l_cost = lcm(l_cost, v.denominator)
            for v in d["shipping"].values():
                l_cost = lcm(l_cost, v.denominator)

    def scale_cost(frac):
        val = frac * l_cost
        assert val.denominator == 1
        return int(val.numerator)

    n_scen = len(scenario_keys)
    m_frac = (Fraction(1, 1) - alpha) * n_scen if n_scen > 0 else Fraction(1, 1)
    m_num = int(m_frac.numerator)
    m_den = int(m_frac.denominator)

    # Check int64 overflow safety
    max_q_all = 0
    max_q_by_scen = {}
    for sk in scenario_keys:
        mq = 0
        for d in scenario_orders[sk]:
            m_dock = max([scale_cost(v) for v in d["dock"].values()], default=0)
            m_ship = max([scale_cost(v) for v in d["shipping"].values()], default=0)
            mq += max(scale_cost(d["reject"]), m_dock + m_ship)
        max_q_by_scen[sk] = mq
        max_q_all = max(max_q_all, mq)

    if max_q_all * (m_num + m_den * max(1, n_scen)) > 10**14:
        return None, False

    model = cp_model.CpModel()

    x_var = {}
    rho2_var = {}
    for s in site_ids:
        x_var[s] = model.NewIntVar(0, sites[s]["limit"] - sites[s]["initial"], f"x_{s}")
        rho2_var[s] = model.NewIntVar(0, sites[s]["limit"], f"rho2_{s}")

    sigma2_var = {
        sup: model.NewIntVar(0, inventory[sup], f"sig2_{sup}") for sup in supplier_ids
    }
    delta2_var = {
        (p_idx, t): model.NewIntVar(0, grp["per_week"], f"del2_{p_idx}_{t}")
        for p_idx, grp in enumerate(throughput)
        for t in future_weeks
    }

    obj_terms = []
    for s in site_ids:
        bc = scale_cost(sites[s]["build"])
        if bc:
            obj_terms.append(m_num * bc * x_var[s])

    a1_var = {}
    w1_var = {}
    d1_by_mw = defaultdict(list)
    d1_by_sup = defaultdict(list)

    for d_idx, d in enumerate(first_orders):
        if not d["placeable"]:
            continue
        rej = scale_cost(d["reject"])
        a_list = []
        for t in d["weeks"]:
            v = model.NewBoolVar(f"a1_{d_idx}_{t}")
            a1_var[(d_idx, t)] = v
            a_list.append(v)
            d1_by_mw[(d["sites"], t)].append(d_idx)
            diff = scale_cost(d["dock"][t]) - rej
            if diff:
                obj_terms.append(m_num * diff * v)
        w_list = []
        for sup in d["suppliers"]:
            v = model.NewBoolVar(f"w1_{d_idx}_{sup}")
            w1_var[(d_idx, sup)] = v
            w_list.append(v)
            d1_by_sup[sup].append(v)
            sc = scale_cost(d["shipping"][sup])
            if sc:
                obj_terms.append(m_num * sc * v)
        model.Add(sum(a_list) <= 1)
        model.Add(sum(a_list) == sum(w_list))

    f1_var = {}
    f1_by_sw = defaultdict(list)
    for (mask, t), d_list in sorted(d1_by_mw.items()):
        f_list = []
        for s in mask:
            ub_f = min(len(d_list), sites[s]["limit"], site_week_cap[s])
            if t in init_set:
                ub_f = min(ub_f, sites[s]["initial"])
            v = model.NewIntVar(0, ub_f, f"f1_{s}_{t}_{len(f1_var)}")
            f1_var[(mask, s, t)] = v
            f_list.append(v)
            f1_by_sw[(s, t)].append(v)
        model.Add(sum(f_list) == sum(a1_var[(d_idx, t)] for d_idx in d_list))

    for s in site_ids:
        init_f = [v for t in init_weeks for v in f1_by_sw[(s, t)]]
        if init_f:
            model.Add(sum(init_f) <= sites[s]["initial"])
        all_f = [v for t in all_weeks for v in f1_by_sw[(s, t)]]
        model.Add(rho2_var[s] == sites[s]["initial"] + x_var[s] - sum(all_f))

    for sup in supplier_ids:
        model.Add(sigma2_var[sup] == inventory[sup] - sum(d1_by_sup[sup]))

    for p_idx, grp in enumerate(throughput):
        pw = grp["per_week"]
        for t in init_weeks:
            used = [v for s in grp["sites"] for v in f1_by_sw[(s, t)]]
            if used:
                model.Add(sum(used) <= pw)
        for t in future_weeks:
            used = [v for s in grp["sites"] for v in f1_by_sw[(s, t)]]
            model.Add(delta2_var[(p_idx, t)] == pw - sum(used))

    eta_var = model.NewIntVar(0, max_q_all, "eta")
    if n_scen > 0:
        obj_terms.append(m_num * eta_var)

    a2_var = {}
    w2_var = {}
    f2_var = {}
    d2_by_scen_mw = {}

    for sk in scenario_keys:
        orders_s = scenario_orders[sk]
        const_q = 0
        q_terms = []
        d_by_mw = defaultdict(list)
        d_by_sup = defaultdict(list)

        for d_idx, d in enumerate(orders_s):
            rej = scale_cost(d["reject"])
            const_q += rej
            if not d["placeable"]:
                continue
            a_list = []
            for t in d["weeks"]:
                v = model.NewBoolVar(f"a2_{sk}_{d_idx}_{t}")
                a2_var[(sk, d_idx, t)] = v
                a_list.append(v)
                d_by_mw[(d["sites"], t)].append(d_idx)
                diff = scale_cost(d["dock"][t]) - rej
                if diff:
                    q_terms.append(diff * v)
            w_list = []
            for sup in d["suppliers"]:
                v = model.NewBoolVar(f"w2_{sk}_{d_idx}_{sup}")
                w2_var[(sk, d_idx, sup)] = v
                w_list.append(v)
                d_by_sup[sup].append(v)
                sc = scale_cost(d["shipping"][sup])
                if sc:
                    q_terms.append(sc * v)
            model.Add(sum(a_list) <= 1)
            model.Add(sum(a_list) == sum(w_list))

        d2_by_scen_mw[sk] = d_by_mw

        f2_by_sw = defaultdict(list)
        for (mask, t), d_list in sorted(d_by_mw.items()):
            f_list = []
            for s in mask:
                ub_f = min(len(d_list), sites[s]["limit"], site_week_cap[s])
                v = model.NewIntVar(0, ub_f, f"f2_{sk}_{s}_{t}_{len(f2_var)}")
                f2_var[(sk, mask, s, t)] = v
                f_list.append(v)
                f2_by_sw[(s, t)].append(v)
            model.Add(sum(f_list) == sum(a2_var[(sk, d_idx, t)] for d_idx in d_list))

        for s in site_ids:
            used = [v for t in future_weeks for v in f2_by_sw[(s, t)]]
            if used:
                model.Add(sum(used) <= rho2_var[s])

        for sup in supplier_ids:
            if d_by_sup[sup]:
                model.Add(sum(d_by_sup[sup]) <= sigma2_var[sup])

        for p_idx, grp in enumerate(throughput):
            for t in future_weeks:
                used = [v for s in grp["sites"] for v in f2_by_sw[(s, t)]]
                if used:
                    model.Add(sum(used) <= delta2_var[(p_idx, t)])

        qv = model.NewIntVar(0, max_q_by_scen[sk], f"q_{sk}")
        ev = model.NewIntVar(0, max_q_by_scen[sk], f"e_{sk}")
        model.Add(qv == const_q + sum(q_terms))
        model.Add(ev >= qv - eta_var)
        obj_terms.append(m_den * ev)

    model.Minimize(sum(obj_terms))

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 2
    solver.parameters.max_time_in_seconds = max(1.0, float(time_limit))
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, False

    x_sol = {}
    for s, v in x_var.items():
        val = int(solver.Value(v))
        if val > 0:
            x_sol[s] = val

    z_sol = {}
    w_sol = {}
    for d_idx, d in enumerate(first_orders):
        if not d["placeable"]:
            continue
        for sup in d["suppliers"]:
            if solver.Value(w1_var[(d_idx, sup)]) == 1:
                w_sol[(d["id"], sup)] = 1
    for (mask, t), d_list in sorted(d1_by_mw.items()):
        placed = [d_idx for d_idx in d_list if solver.Value(a1_var[(d_idx, t)]) == 1]
        pos = 0
        for s in mask:
            cnt = int(solver.Value(f1_var[(mask, s, t)]))
            for _ in range(cnt):
                z_sol[(first_orders[placed[pos]]["id"], s, t)] = 1
                pos += 1

    for sk in scenario_keys:
        orders_s = scenario_orders[sk]
        for d_idx, d in enumerate(orders_s):
            if not d["placeable"]:
                continue
            for sup in d["suppliers"]:
                if solver.Value(w2_var[(sk, d_idx, sup)]) == 1:
                    w_sol[(d["id"], sup)] = 1
        for (mask, t), d_list in sorted(d2_by_scen_mw[sk].items()):
            placed = [d_idx for d_idx in d_list if solver.Value(a2_var[(sk, d_idx, t)]) == 1]
            pos = 0
            for s in mask:
                cnt = int(solver.Value(f2_var[(sk, mask, s, t)]))
                for _ in range(cnt):
                    z_sol[(orders_s[placed[pos]]["id"], s, t)] = 1
                    pos += 1

    return (x_sol, z_sol, w_sol), (status == cp_model.OPTIMAL)


def solve_ortools_mip(milp_data, time_limit):
    from ortools.linear_solver import pywraplp

    solver = None
    for name in ("HIGHS", "SCIP", "CBC"):
        solver = pywraplp.Solver.CreateSolver(name)
        if solver is not None:
            break
    if solver is None:
        return None, False

    try:
        solver.SetNumThreads(2)
    except Exception:
        pass
    solver.SetTimeLimit(int(max(1.0, float(time_limit)) * 1000))

    inf = solver.infinity()
    n = milp_data["n_vars"]
    vars_list = []
    for i in range(n):
        lb = -inf if math.isinf(milp_data["lbs"][i]) else milp_data["lbs"][i]
        ub = inf if math.isinf(milp_data["ubs"][i]) else milp_data["ubs"][i]
        if milp_data["is_int"][i]:
            v = solver.IntVar(lb, ub, f"v{i}")
        else:
            v = solver.NumVar(lb, ub, f"v{i}")
        vars_list.append(v)

    obj = solver.Objective()
    for i, coef in enumerate(milp_data["costs"]):
        if coef != 0.0:
            obj.SetCoefficient(vars_list[i], coef)
    obj.SetMinimization()

    for agg, rlb, rub in milp_data["rows"]:
        if not agg:
            continue
        rl = -inf if math.isinf(rlb) else rlb
        ru = inf if math.isinf(rub) else rub
        ct = solver.RowConstraint(rl, ru, "")
        for col, coef in agg.items():
            ct.SetCoefficient(vars_list[col], coef)

    status = solver.Solve()
    if status in (pywraplp.Solver.OPTIMAL, pywraplp.Solver.FEASIBLE):
        sol = [v.solution_value() for v in vars_list]
        return sol, (status == pywraplp.Solver.OPTIMAL)
    return None, False


def solve_pulp(milp_data, time_limit):
    import pulp

    prob = pulp.LpProblem("cloud_capacity", pulp.LpMinimize)
    n = milp_data["n_vars"]
    vars_list = []
    for i in range(n):
        lb = None if math.isinf(milp_data["lbs"][i]) else milp_data["lbs"][i]
        ub = None if math.isinf(milp_data["ubs"][i]) else milp_data["ubs"][i]
        cat = pulp.LpInteger if milp_data["is_int"][i] else pulp.LpContinuous
        vars_list.append(pulp.LpVariable(f"v_{i}", lowBound=lb, upBound=ub, cat=cat))

    prob += pulp.lpSum(
        milp_data["costs"][i] * vars_list[i]
        for i in range(n)
        if milp_data["costs"][i] != 0.0
    )

    for r_idx, (agg, rlb, rub) in enumerate(milp_data["rows"]):
        if not agg:
            continue
        expr = pulp.lpSum(coef * vars_list[col] for col, coef in agg.items())
        if rlb == rub:
            prob += (expr == rlb, f"eq_{r_idx}")
        else:
            if not math.isinf(rlb):
                prob += (expr >= rlb, f"ge_{r_idx}")
            if not math.isinf(rub):
                prob += (expr <= rub, f"le_{r_idx}")

    solver = pulp.PULP_CBC_CMD(
        msg=False,
        threads=2,
        timeLimit=max(1.0, float(time_limit)),
        gapRel=0.0,
    )
    prob.solve(solver)
    status_str = pulp.LpStatus.get(prob.status, "")
    sol = [pulp.value(v) for v in vars_list]
    if all(v is not None for v in sol):
        return sol, (status_str == "Optimal")
    return None, False


def solve_greedy_fallback(inst):
    """Pure-Python guaranteed-feasible greedy fallback."""
    sites = inst["sites"]
    site_ids = inst["site_ids"]
    inventory = inst["inventory"]
    throughput = inst["throughput"]
    init_set = inst["init_set"]
    future_weeks = inst["future_weeks"]

    def eval_with_x(x_map):
        z_sol = {}
        w_sol = {}
        rem_init = {s: sites[s]["initial"] for s in site_ids}
        rem_all = {s: sites[s]["initial"] + x_map[s] for s in site_ids}
        rem_sup = dict(inventory)
        rem_tp = {
            (p_idx, t): grp["per_week"]
            for p_idx, grp in enumerate(throughput)
            for t in inst["all_weeks"]
        }
        groups_by_site = defaultdict(list)
        for p_idx, grp in enumerate(throughput):
            for s in grp["sites"]:
                groups_by_site[s].append(p_idx)

        # Greedy stage 1
        cands1 = []
        for d in inst["first_orders"]:
            if not d["placeable"]:
                continue
            best_save = d["reject"] - min(d["dock"].values()) - min(d["shipping"].values())
            cands1.append((best_save, d))
        cands1.sort(key=lambda item: item[0], reverse=True)

        for _, d in cands1:
            best_choice = None
            best_cost = d["reject"]
            for t in d["weeks"]:
                for s in d["sites"]:
                    if rem_all[s] <= 0:
                        continue
                    if t in init_set and rem_init[s] <= 0:
                        continue
                    if any(rem_tp[(p_idx, t)] <= 0 for p_idx in groups_by_site[s]):
                        continue
                    for sup in d["suppliers"]:
                        if rem_sup[sup] <= 0:
                            continue
                        cost = d["dock"][t] + d["shipping"][sup]
                        if cost < best_cost:
                            best_cost = cost
                            best_choice = (s, t, sup)
            if best_choice is not None:
                s, t, sup = best_choice
                z_sol[(d["id"], s, t)] = 1
                w_sol[(d["id"], sup)] = 1
                rem_all[s] -= 1
                if t in init_set:
                    rem_init[s] -= 1
                rem_sup[sup] -= 1
                for p_idx in groups_by_site[s]:
                    rem_tp[(p_idx, t)] -= 1

        # Greedy stage 2 per scenario
        for sk in inst["scenario_keys"]:
            sc_rows = dict(rem_all)
            sc_sup = dict(rem_sup)
            sc_tp = {
                (p_idx, t): rem_tp[(p_idx, t)]
                for p_idx in range(len(throughput))
                for t in future_weeks
            }
            cands2 = []
            for d in inst["scenario_orders"][sk]:
                if not d["placeable"]:
                    continue
                best_save = d["reject"] - min(d["dock"].values()) - min(d["shipping"].values())
                cands2.append((best_save, d))
            cands2.sort(key=lambda item: item[0], reverse=True)

            for _, d in cands2:
                best_choice = None
                best_cost = d["reject"]
                for t in d["weeks"]:
                    for s in d["sites"]:
                        if sc_rows[s] <= 0:
                            continue
                        if any(sc_tp[(p_idx, t)] <= 0 for p_idx in groups_by_site[s]):
                            continue
                        for sup in d["suppliers"]:
                            if sc_sup[sup] <= 0:
                                continue
                            cost = d["dock"][t] + d["shipping"][sup]
                            if cost < best_cost:
                                best_cost = cost
                                best_choice = (s, t, sup)
                if best_choice is not None:
                    s, t, sup = best_choice
                    z_sol[(d["id"], s, t)] = 1
                    w_sol[(d["id"], sup)] = 1
                    sc_rows[s] -= 1
                    sc_sup[sup] -= 1
                    for p_idx in groups_by_site[s]:
                        sc_tp[(p_idx, t)] -= 1

        x_sparse = {s: v for s, v in x_map.items() if v > 0}
        ev = verify_and_evaluate(inst, x_sparse, z_sol, w_sol)
        return ev["total_obj"], (x_sparse, z_sol, w_sol)

    # Coordinate hill climbing on x
    cur_x = {s: 0 for s in site_ids}
    best_obj, best_sol = eval_with_x(cur_x)
    improved = True
    while improved:
        improved = False
        for s in site_ids:
            max_add = sites[s]["limit"] - sites[s]["initial"]
            if cur_x[s] < max_add:
                cand_x = dict(cur_x)
                cand_x[s] += 1
                obj, sol = eval_with_x(cand_x)
                if obj < best_obj:
                    best_obj = obj
                    best_sol = sol
                    cur_x = cand_x
                    improved = True
    return best_sol


def solve_instance(inst, start_time, seconds_left):
    reserve = min(30.0, max(5.0, seconds_left * 0.1))
    deadline = start_time + max(5.0, seconds_left - reserve)

    milp_data = build_aggregated_milp(inst)

    best_sol = None
    best_eval = None
    proven_optimal = False

    def consider(candidate_sol, is_opt):
        nonlocal best_sol, best_eval, proven_optimal
        if candidate_sol is None:
            return
        x_s, z_s, w_s = candidate_sol
        ev = verify_and_evaluate(inst, x_s, z_s, w_s)
        if best_eval is None or ev["total_obj"] < best_eval["total_obj"]:
            best_sol = (x_s, z_s, w_s)
            best_eval = ev
            proven_optimal = bool(is_opt)
        elif is_opt and ev["total_obj"] == best_eval["total_obj"]:
            proven_optimal = True

    milp_backends = [
        ("gurobi", solve_gurobi),
        ("highspy", solve_highspy),
        ("scipy_milp", solve_scipy_milp),
        ("ortools_mip", solve_ortools_mip),
        ("pulp", solve_pulp),
    ]

    # Try MILP solvers in priority order; stop immediately once proven optimal.
    attempted_any_mip = False
    for idx, (name, fn) in enumerate(milp_backends):
        rem = deadline - time.monotonic()
        if rem <= 1.0:
            break
        # Give primary working backend most of the budget, keeping a slice for CP-SAT if needed
        budget = rem * 0.8 if (not attempted_any_mip and rem > 20.0) else rem
        try:
            col_vals, is_opt = fn(milp_data, budget)
        except Exception:
            continue
        attempted_any_mip = True
        if col_vals is not None:
            try:
                cand = extract_decisions_from_milp(inst, milp_data, col_vals)
                consider(cand, is_opt)
            except Exception:
                pass
        if proven_optimal:
            break
        # If a strong MIP solver already ran and hit time limit, try CP-SAT next
        if best_sol is not None:
            break

    # If not yet proven optimal, try CP-SAT
    if not proven_optimal:
        rem = deadline - time.monotonic()
        if rem > 1.0:
            try:
                cand, is_opt = solve_cpsat(inst, rem)
                consider(cand, is_opt)
            except Exception:
                pass

    # Ultimate pure-Python fallback if no external solver succeeded
    if best_sol is None:
        cand = solve_greedy_fallback(inst)
        consider(cand, False)

    return best_sol, best_eval, proven_optimal


def load_template_metadata(instance_path):
    meta = {
        "problem_id": "P0058",
        "schema_version": "benchmark.template.v1",
    }
    tpl_path = instance_path.parent / "solution_template.json"
    if tpl_path.is_file():
        try:
            with tpl_path.open("r", encoding="utf-8") as f:
                tpl = json.load(f)
            if "problem_id" in tpl:
                meta["problem_id"] = tpl["problem_id"]
            if "schema_version" in tpl:
                meta["schema_version"] = tpl["schema_version"]
        except Exception:
            pass
    return meta


def main():
    start_time = time.monotonic()
    if len(sys.argv) < 3:
        sys.stderr.write("Usage: python -IB solver.py INSTANCE_JSON OUTPUT_JSON\n")
        sys.exit(2)

    instance_path = Path(sys.argv[1])
    output_path = Path(sys.argv[2])

    seconds_left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "3600"))

    raw_bytes = instance_path.read_bytes()
    instance_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    data = json.loads(raw_bytes.decode("utf-8"))

    inst = parse_instance(data)
    (x_sol, z_sol, w_sol), ev, is_optimal = solve_instance(inst, start_time, seconds_left)

    # Final independent verification
    ev_check = verify_and_evaluate(inst, x_sol, z_sol, w_sol)
    assert ev_check["total_obj"] == ev["total_obj"]

    # Build sparse primal.selected dictionary with exact required keys
    selected = {}
    for s in sorted(x_sol.keys()):
        val = int(x_sol[s])
        if val > 0:
            selected[f"x:{s}"] = val
    for oid, s, t in sorted(z_sol.keys(), key=lambda k: (k[0], k[1], k[2])):
        selected[f"z:{oid}:{s}:{t}"] = 1
    for oid, sup in sorted(w_sol.keys()):
        selected[f"w:{oid}:{sup}"] = 1

    meta = load_template_metadata(instance_path)
    total_obj_float = float(ev["total_obj"])

    output_payload = {
        "problem_id": meta["problem_id"],
        "schema_version": meta["schema_version"],
        "instance_sha256": instance_sha256,
        "objective": total_obj_float,
        "status": "optimal" if is_optimal else "feasible",
        "decisions": {
            "primal": {
                "selected": selected,
            },
            "risk": {
                "alpha": float(inst["alpha"]),
                "eta": float(ev["eta"]),
                "theta": float(ev["theta"]),
                "scenario_costs": {
                    sk: float(ev["scenario_costs"][sk]) for sk in inst["scenario_keys"]
                },
                "excess": {
                    sk: float(ev["excess"][sk]) for sk in inst["scenario_keys"]
                },
            },
            "cost_breakdown": {
                "first_stage_order_cost": float(ev["first_order_cost"]),
                "build_cost": float(ev["build_cost"]),
                "cvar": float(ev["theta"]),
                "total_objective": total_obj_float,
            },
        },
    }

    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(
        json.dumps(output_payload, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()
