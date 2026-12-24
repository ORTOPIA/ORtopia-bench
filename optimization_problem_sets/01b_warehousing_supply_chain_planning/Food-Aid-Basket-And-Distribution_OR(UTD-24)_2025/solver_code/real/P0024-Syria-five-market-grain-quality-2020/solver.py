import sys
import os
import json
import math
import time
import hashlib
import heapq
import random
import traceback

os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")

np = None
coo_matrix = None
milp = None
linprog = None
Bounds = None
LinearConstraint = None

try:
    import numpy as _np
    np = _np
except Exception:
    np = None

try:
    from scipy.sparse import coo_matrix as _coo_matrix
    coo_matrix = _coo_matrix
except Exception:
    coo_matrix = None

try:
    from scipy.optimize import milp as _milp
    from scipy.optimize import Bounds as _Bounds
    from scipy.optimize import LinearConstraint as _LinearConstraint
    milp = _milp
    Bounds = _Bounds
    LinearConstraint = _LinearConstraint
except Exception:
    milp = None
    Bounds = None
    LinearConstraint = None

try:
    from scipy.optimize import linprog as _linprog
    linprog = _linprog
except Exception:
    linprog = None


INSTANCE_SHA256 = "ce03b29255b66a0a82782d8e4c676bf453fce023e34b8d42e856f09186dc26d2"


def _clean_num(x, default=0.0):
    try:
        v = float(x)
        if not math.isfinite(v):
            return float(default)
        return v
    except Exception:
        return float(default)


def _as_list(obj):
    if isinstance(obj, list):
        return obj
    if isinstance(obj, dict):
        for k in ("items", "values", "data", "list"):
            if isinstance(obj.get(k), list):
                return obj[k]
    return None


def _clean_keys(d):
    if not isinstance(d, dict):
        return []
    out = []
    for k in d.keys():
        if isinstance(k, str) and (
            k.startswith("__")
            or k in ("array_length", "first_items", "template")
        ):
            continue
        out.append(k)
    return out


def parse_instance(inst):
    d = {}

    foods = _as_list(inst.get("foods"))
    if not foods:
        nd = inst.get("nutrition_per_g", {})
        if isinstance(nd, dict):
            foods = _clean_keys(nd)
    if not foods:
        pp = inst.get("procurement_price", {})
        union = []
        if isinstance(pp, dict):
            for s in _clean_keys(pp):
                sd = pp.get(s, {})
                if isinstance(sd, dict):
                    for f in _clean_keys(sd):
                        if f not in union:
                            union.append(f)
        foods = union
    foods = [str(f) for f in foods]
    d["foods"] = foods

    proc_price = inst.get("procurement_price", {})
    if not isinstance(proc_price, dict):
        proc_price = {}
    d["proc_price"] = proc_price

    sources = _as_list(inst.get("sources"))
    if not sources:
        sources = _clean_keys(proc_price)
    sources = [str(s) for s in sources]
    d["sources"] = sources

    demand_raw = inst.get("demand", {})
    demand_vals = {}
    demand_nodes = []
    if isinstance(demand_raw, dict):
        for k in _clean_keys(demand_raw):
            v = demand_raw.get(k)
            if isinstance(v, (int, float)):
                demand_nodes.append(str(k))
                demand_vals[str(k)] = _clean_num(v, 0.0)
    else:
        dl = _as_list(demand_raw)
        if dl:
            for item in dl:
                if isinstance(item, dict):
                    name = item.get("node") or item.get("name") or item.get("id")
                    val = item.get("value") or item.get("demand") or item.get("population") or 0.0
                    if name is not None:
                        demand_nodes.append(str(name))
                        demand_vals[str(name)] = _clean_num(val, 0.0)
    d["demand_nodes"] = demand_nodes
    d["demand_vals"] = demand_vals

    edges = _as_list(inst.get("edges"))
    if not edges:
        edges = []
    clean_edges = []
    for e in edges:
        if not isinstance(e, dict):
            continue
        u = e.get("from", e.get("u", e.get("source")))
        v = e.get("to", e.get("v", e.get("target")))
        if u is None or v is None:
            continue
        clean_edges.append({
            "from": str(u),
            "to": str(v),
            "cost": _clean_num(e.get("cost", e.get("transport_cost", 0.0)), 0.0),
            "cap": _clean_num(e.get("cap", e.get("capacity", 1e12)), 1e12),
            "distance_m": _clean_num(e.get("distance_m", 0.0), 0.0),
            "duration_s": _clean_num(e.get("duration_s", 0.0), 0.0),
        })
    d["edges"] = clean_edges

    trans = _as_list(inst.get("transshipment"))
    if trans is None:
        tv = inst.get("transshipment")
        if isinstance(tv, dict):
            ks = _clean_keys(tv)
            if ks:
                trans = ks
    if not trans:
        known = set(sources) | set(demand_nodes)
        inferred = []
        for e in clean_edges:
            for n in (e["from"], e["to"]):
                if n not in known and n not in inferred:
                    inferred.append(n)
        trans = inferred
    trans = [str(t) for t in trans]
    d["trans"] = trans

    d["days"] = _clean_num(inst.get("days", 92.0), 92.0)
    d["gamma"] = _clean_num(inst.get("gamma_g_per_t", 1000000.0), 1000000.0)
    d["minimum_score"] = _clean_num(inst.get("minimum_score", 0.0), 0.0)

    proc_cap = inst.get("procurement_cap_t", {})
    if not isinstance(proc_cap, dict):
        proc_cap = {}
    d["proc_cap"] = proc_cap

    nutrition = inst.get("nutrition_per_g", {})
    if not isinstance(nutrition, dict):
        nutrition = {}
    d["nutrition"] = nutrition

    req = inst.get("requirement_per_day", {})
    if not isinstance(req, dict):
        req = {}
    d["requirement"] = req

    food_min = inst.get("food_min_g", {})
    food_max = inst.get("food_max_g", {})
    fixed = inst.get("fixed_g", {})
    if not isinstance(food_min, dict):
        food_min = {}
    if not isinstance(food_max, dict):
        food_max = {}
    if not isinstance(fixed, dict):
        fixed = {}
    d["food_min"] = food_min
    d["food_max"] = food_max
    d["fixed"] = fixed

    groups = inst.get("groups", {})
    if not isinstance(groups, dict):
        groups = {}
    d["groups"] = groups

    net = inst.get("network", {})
    if not isinstance(net, dict):
        net = {}

    W = _as_list(net.get("weights"))
    if not W:
        W = []
    if W and not isinstance(W[0], (list, tuple)):
        W = []

    bias = _as_list(net.get("bias"))
    if not bias:
        bias = []
    out_w = _as_list(net.get("output_weights"))
    if not out_w:
        out_w = []
    pre_lo = _as_list(net.get("pre_lo"))
    if not pre_lo:
        pre_lo = []
    pre_hi = _as_list(net.get("pre_hi"))
    if not pre_hi:
        pre_hi = []

    R = len(W)
    if R == 0:
        R = len(bias)
        if R == 0:
            R = len(out_w)

    def pad(vals, n, fill):
        vals = list(vals) if vals else []
        vals = [_clean_num(v, fill) for v in vals[:n]]
        while len(vals) < n:
            vals.append(fill)
        return vals

    K = len(foods)
    weights_clean = []
    for r in range(R):
        row = W[r] if r < len(W) and isinstance(W[r], (list, tuple)) else []
        row = list(row)
        if len(row) < K:
            row = row + [0.0] * (K - len(row))
        row = [_clean_num(v, 0.0) for v in row[:K]]
        weights_clean.append(row)

    d["weights"] = weights_clean
    d["bias"] = pad(bias, R, 0.0)
    d["output_weights"] = pad(out_w, R, 0.0)
    d["output_bias"] = _clean_num(net.get("output_bias", 0.0), 0.0)
    d["pre_lo"] = pad(pre_lo, R, -1e6)
    d["pre_hi"] = pad(pre_hi, R, 1e6)
    d["R"] = R
    d["K"] = K
    return d


def network_eval(d, x):
    K = d["K"]
    R = d["R"]
    W = d["weights"]
    b = d["bias"]
    outw = d["output_weights"]
    s_vals = []
    a_vals = []
    for r in range(R):
        val = b[r]
        wr = W[r]
        for k in range(min(K, len(wr))):
            val += wr[k] * x[k]
        s_vals.append(val)
        a_vals.append(val if val > 0.0 else 0.0)
    score = d["output_bias"]
    for r in range(min(R, len(outw))):
        score += outw[r] * a_vals[r]
    return score, s_vals, a_vals


def get_food_bounds(d):
    K = d["K"]
    foods = d["foods"]
    fmin = d["food_min"]
    fmax = d["food_max"]
    fixed = d["fixed"]
    lb = [0.0] * K
    ub = [1e6] * K
    fixed_flags = [False] * K
    for k, f in enumerate(foods):
        lo = _clean_num(fmin.get(f, 0.0), 0.0)
        hi = _clean_num(fmax.get(f, 1e6), 1e6)
        if hi < lo:
            hi = lo
        if f in fixed:
            v = _clean_num(fixed[f], lo)
            lo = v
            hi = v
            fixed_flags[k] = True
        lb[k] = lo
        ub[k] = hi
    return lb, ub, fixed_flags


def solve_milp(d, time_limit):
    if milp is None or np is None or coo_matrix is None:
        return None

    K = d["K"]
    R = d["R"]
    foods = d["foods"]
    sources = d["sources"]
    trans = d["trans"]
    demand_nodes = d["demand_nodes"]
    demand_vals = d["demand_vals"]
    edges = d["edges"]
    E = len(edges)
    days = d["days"]
    gamma = d["gamma"]
    min_score = d["minimum_score"]
    W = d["weights"]
    bias = d["bias"]
    outw = d["output_weights"]
    out_bias = d["output_bias"]
    pre_lo = d["pre_lo"]
    pre_hi = d["pre_hi"]

    x_lb_l, x_ub_l, fixed_flags = get_food_bounds(d)

    # Variable blocks:
    # x:      [0, K)
    # s:      [K, K+R)
    # a:      [K+R, K+2R)
    # delta:  [K+2R, K+3R)
    # flow:   [K+3R, K+3R+E*K)
    x0 = 0
    s0 = K
    a0 = K + R
    delta0 = K + 2 * R
    f0 = K + 3 * R
    nvar = f0 + E * K

    def fidx(e, k):
        return f0 + e * K + k

    c = np.zeros(nvar, dtype=float)
    vlb = np.zeros(nvar, dtype=float)
    vub = np.full(nvar, np.inf, dtype=float)
    integrality = np.zeros(nvar, dtype=np.int32)

    # x bounds
    for k in range(K):
        vlb[x0 + k] = x_lb_l[k]
        vub[x0 + k] = x_ub_l[k]

    # Hidden variables
    for r in range(R):
        vlb[s0 + r] = pre_lo[r]
        vub[s0 + r] = pre_hi[r]
        vlb[a0 + r] = 0.0
        vub[a0 + r] = max(0.0, pre_hi[r])
        vlb[delta0 + r] = 0.0
        vub[delta0 + r] = 1.0
        integrality[delta0 + r] = 1

        # Safe branch fixing from the stated raw-response bounds themselves.
        if pre_hi[r] <= 0.0:
            vlb[delta0 + r] = 0.0
            vub[delta0 + r] = 0.0
            vub[a0 + r] = 0.0
        elif pre_lo[r] >= 0.0:
            vlb[delta0 + r] = 1.0
            vub[delta0 + r] = 1.0

    # Arc-based node incidence
    out_edges = {}
    in_edges = {}
    for ei, e in enumerate(edges):
        u = e["from"]
        v = e["to"]
        out_edges.setdefault(u, []).append(ei)
        in_edges.setdefault(v, []).append(ei)

    # Flow bounds and objective
    for ei, e in enumerate(edges):
        cap_e = max(0.0, _clean_num(e.get("cap", 1e12), 1e12))
        transport_cost = _clean_num(e.get("cost", 0.0), 0.0)
        u = e["from"]
        is_source = u in sources
        for k, food in enumerate(foods):
            vid = fidx(ei, k)
            vlb[vid] = 0.0
            vub[vid] = cap_e
            price_coef = 0.0
            if is_source:
                sd = d["proc_price"].get(u, {})
                if isinstance(sd, dict):
                    if food in sd:
                        price_coef = _clean_num(sd.get(food), 1e6)
                    else:
                        price_coef = 1e6
                else:
                    price_coef = 1e6
            c[vid] = transport_cost + price_coef

    row_indices = []
    col_indices = []
    values = []
    row_lo = []
    row_hi = []

    def add_row(coeffs, lo, hi):
        rid = len(row_lo)
        for col, val in coeffs.items():
            if val is None:
                continue
            fv = float(val)
            if fv != 0.0 and math.isfinite(fv):
                row_indices.append(rid)
                col_indices.append(int(col))
                values.append(fv)
        row_lo.append(float(lo))
        row_hi.append(float(hi))

    # Raw hidden response definitions: s_r - sum_k W[r,k] * x_k = bias_r
    for r in range(R):
        coeff = {s0 + r: 1.0}
        wr = W[r]
        for k in range(min(K, len(wr))):
            w = wr[k]
            if w != 0.0:
                coeff[x0 + k] = coeff.get(x0 + k, 0.0) - w
        add_row(coeff, bias[r], bias[r])

    # ReLU MILP formulation:
    # a >= s
    # a <= s - L*(1-delta)
    # a <= U*delta
    for r in range(R):
        L = pre_lo[r]
        U = pre_hi[r]

        # s - a <= 0
        add_row({s0 + r: 1.0, a0 + r: -1.0}, -np.inf, 0.0)

        # a - s - L*delta <= -L
        coeff = {a0 + r: 1.0, s0 + r: -1.0}
        if L != 0.0:
            coeff[delta0 + r] = -L
        add_row(coeff, -np.inf, -L)

        # a - U*delta <= 0
        coeff = {a0 + r: 1.0}
        if U != 0.0:
            coeff[delta0 + r] = -U
        add_row(coeff, -np.inf, 0.0)

    # Palatability score
    score_coeff = {}
    for r in range(R):
        if outw[r] != 0.0:
            score_coeff[a0 + r] = outw[r]
    if score_coeff:
        add_row(score_coeff, min_score - out_bias, np.inf)
    else:
        if out_bias < min_score - 1e-12:
            return None

    # Food groups
    food_index = {f: k for k, f in enumerate(foods)}
    for gname, ginfo in d["groups"].items():
        if not isinstance(ginfo, dict):
            continue
        gf = _as_list(ginfo.get("foods"))
        if not gf:
            continue
        gmin = _clean_num(ginfo.get("min", 0.0), 0.0)
        gmax = _clean_num(ginfo.get("max", 1e12), 1e12)
        coeff = {}
        for f in gf:
            f = str(f)
            if f in food_index:
                k = food_index[f]
                coeff[x0 + k] = coeff.get(x0 + k, 0.0) + 1.0
        if coeff:
            add_row(coeff, gmin, gmax)

    # Nutrient requirements
    for nutrient, req_val in d["requirement"].items():
        rv = _clean_num(req_val, 0.0)
        coeff = {}
        for k, f in enumerate(foods):
            fd = d["nutrition"].get(f, {})
            if isinstance(fd, dict):
                val = _clean_num(fd.get(nutrient, 0.0), 0.0)
            else:
                val = 0.0
            if val != 0.0:
                coeff[x0 + k] = val
        if coeff:
            add_row(coeff, rv, np.inf)
        elif rv > 0.0:
            return None

    # Demand equalities:
    # sum_{arcs into d} flow(arc,k) = population_d * days / gamma * x_k
    for node in demand_nodes:
        pop = demand_vals.get(node, 0.0)
        factor = pop * days / gamma
        incoming = in_edges.get(node, [])
        for k in range(K):
            coeff = {x0 + k: -factor}
            for ei in incoming:
                vid = fidx(ei, k)
                coeff[vid] = coeff.get(vid, 0.0) + 1.0
            add_row(coeff, 0.0, 0.0)

    # Transshipment conservation
    for node in trans:
        outs = out_edges.get(node, [])
        ins = in_edges.get(node, [])
        for k in range(K):
            coeff = {}
            for ei in outs:
                vid = fidx(ei, k)
                coeff[vid] = coeff.get(vid, 0.0) + 1.0
            for ei in ins:
                vid = fidx(ei, k)
                coeff[vid] = coeff.get(vid, 0.0) - 1.0
            if coeff:
                add_row(coeff, 0.0, 0.0)

    # Transport arc capacities (aggregate over foods)
    for ei, e in enumerate(edges):
        cap_e = max(0.0, _clean_num(e.get("cap", 1e12), 1e12))
        coeff = {}
        for k in range(K):
            vid = fidx(ei, k)
            coeff[vid] = 1.0
        add_row(coeff, -np.inf, cap_e)

    # Procurement capacities at sources per food
    for s in sources:
        outs = out_edges.get(s, [])
        sc = d["proc_cap"].get(s, {})
        if not isinstance(sc, dict):
            sc = {}
        for k, food in enumerate(foods):
            if food in sc:
                cap_sf = max(0.0, _clean_num(sc.get(food), 0.0))
            else:
                cap_sf = 0.0
            coeff = {}
            for ei in outs:
                vid = fidx(ei, k)
                coeff[vid] = 1.0
            if coeff:
                add_row(coeff, -np.inf, cap_sf)
            elif cap_sf < 0.0:
                return None

    A = coo_matrix(
        (values, (row_indices, col_indices)),
        shape=(len(row_lo), nvar)
    ).tocsc()

    constraints = LinearConstraint(
        A,
        np.array(row_lo, dtype=float),
        np.array(row_hi, dtype=float)
    )

    bounds = Bounds(vlb, vub)

    tl = max(5.0, float(time_limit))
    options = {
        "disp": False,
        "presolve": True,
        "time_limit": tl,
        "mip_rel_gap": 1e-5,
    }

    res = milp(
        c=c,
        integrality=integrality,
        bounds=bounds,
        constraints=constraints,
        options=options
    )

    if res is None or getattr(res, "x", None) is None:
        return None

    sol = res.x
    if np is not None and not np.all(np.isfinite(sol)):
        return None

    x = [float(sol[x0 + k]) for k in range(K)]
    flows = [[0.0] * K for _ in range(E)]
    for ei in range(E):
        for k in range(K):
            val = float(sol[fidx(ei, k)])
            if val < 0.0 and val > -1e-6:
                val = 0.0
            flows[ei][k] = max(0.0, val)

    # Clip tiny violations of basket bounds.
    for k in range(K):
        lo = x_lb_l[k]
        hi = x_ub_l[k]
        if x[k] < lo and lo - x[k] < 1e-5:
            x[k] = lo
        if x[k] > hi and x[k] - hi < 1e-5:
            x[k] = hi
        x[k] = max(lo, min(hi, x[k]))

    return x, flows


def solve_basket_lp(d):
    if linprog is None or np is None or coo_matrix is None:
        return None
    K = d["K"]
    foods = d["foods"]
    lb, ub, _ = get_food_bounds(d)

    c = np.zeros(K, dtype=float)
    for k, f in enumerate(foods):
        best_price = 1e6
        for s in d["sources"]:
            sd = d["proc_price"].get(s, {})
            if isinstance(sd, dict) and f in sd:
                v = _clean_num(sd[f], 1e6)
                if v < best_price:
                    best_price = v
        c[k] = best_price

    row_i = []
    row_j = []
    row_v = []
    bub = []

    def add_ub(coeffs, rhs):
        rid = len(bub)
        for col, val in coeffs.items():
            if val != 0.0:
                row_i.append(rid)
                row_j.append(int(col))
                row_v.append(float(val))
        bub.append(float(rhs))

    food_index = {f: k for k, f in enumerate(foods)}

    for gname, ginfo in d["groups"].items():
        if not isinstance(ginfo, dict):
            continue
        gf = _as_list(ginfo.get("foods"))
        if not gf:
            continue
        gmin = _clean_num(ginfo.get("min", 0.0), 0.0)
        gmax = _clean_num(ginfo.get("max", 1e12), 1e12)
        coeff = {}
        for f in gf:
            f = str(f)
            if f in food_index:
                k = food_index[f]
                coeff[k] = coeff.get(k, 0.0) + 1.0
        if coeff:
            add_ub(coeff, gmax)
            add_ub({k: -v for k, v in coeff.items()}, -gmin)

    for nutrient, req_val in d["requirement"].items():
        rv = _clean_num(req_val, 0.0)
        coeff = {}
        for k, f in enumerate(foods):
            fd = d["nutrition"].get(f, {})
            val = _clean_num(fd.get(nutrient, 0.0), 0.0) if isinstance(fd, dict) else 0.0
            if val != 0.0:
                coeff[k] = -val
        if coeff:
            add_ub(coeff, -rv)

    if row_i:
        Aub = coo_matrix((row_v, (row_i, row_j)), shape=(len(bub), K)).tocsc()
    else:
        Aub = None
        bub = None

    try:
        res = linprog(
            c,
            A_ub=Aub,
            b_ub=None if bub is None else np.array(bub, dtype=float),
            bounds=[(lb[k], ub[k]) for k in range(K)],
            method="highs"
        )
    except Exception:
        return None

    if not getattr(res, "success", False) or getattr(res, "x", None) is None:
        return None
    return [max(lb[k], min(ub[k], float(res.x[k]))) for k in range(K)]


def solve_flows_lp(d, x):
    if linprog is None or np is None or coo_matrix is None:
        return None

    K = d["K"]
    foods = d["foods"]
    sources = d["sources"]
    trans = d["trans"]
    demand_nodes = d["demand_nodes"]
    demand_vals = d["demand_vals"]
    edges = d["edges"]
    E = len(edges)
    days = d["days"]
    gamma = d["gamma"]
    nv = E * K

    c = np.zeros(nv, dtype=float)
    out_edges = {}
    in_edges = {}
    for ei, e in enumerate(edges):
        u = e["from"]
        v = e["to"]
        out_edges.setdefault(u, []).append(ei)
        in_edges.setdefault(v, []).append(ei)

    for ei, e in enumerate(edges):
        u = e["from"]
        transport = _clean_num(e.get("cost", 0.0), 0.0)
        is_source = u in sources
        for k, food in enumerate(foods):
            pc = 0.0
            if is_source:
                sd = d["proc_price"].get(u, {})
                pc = _clean_num(sd.get(food), 1e6) if isinstance(sd, dict) else 1e6
            c[ei * K + k] = transport + pc

    # Equality rows
    eq_i = []
    eq_j = []
    eq_v = []
    beq = []

    def add_eq(coeffs, rhs):
        rid = len(beq)
        for col, val in coeffs.items():
            if val != 0.0:
                eq_i.append(rid)
                eq_j.append(int(col))
                eq_v.append(float(val))
        beq.append(float(rhs))

    for node in demand_nodes:
        pop = demand_vals.get(node, 0.0)
        factor = pop * days / gamma
        incoming = in_edges.get(node, [])
        for k in range(K):
            coeff = {}
            for ei in incoming:
                coeff[ei * K + k] = 1.0
            add_eq(coeff, factor * x[k])

    for node in trans:
        outs = out_edges.get(node, [])
        ins = in_edges.get(node, [])
        for k in range(K):
            coeff = {}
            for ei in outs:
                col = ei * K + k
                coeff[col] = coeff.get(col, 0.0) + 1.0
            for ei in ins:
                col = ei * K + k
                coeff[col] = coeff.get(col, 0.0) - 1.0
            if coeff:
                add_eq(coeff, 0.0)

    # Inequality rows
    ub_i = []
    ub_j = []
    ub_v = []
    bub = []

    def add_ub(coeffs, rhs):
        rid = len(bub)
        for col, val in coeffs.items():
            if val != 0.0:
                ub_i.append(rid)
                ub_j.append(int(col))
                ub_v.append(float(val))
        bub.append(float(rhs))

    for ei, e in enumerate(edges):
        cap_e = max(0.0, _clean_num(e.get("cap", 1e12), 1e12))
        coeff = {ei * K + k: 1.0 for k in range(K)}
        add_ub(coeff, cap_e)

    for s in sources:
        outs = out_edges.get(s, [])
        sc = d["proc_cap"].get(s, {})
        if not isinstance(sc, dict):
            sc = {}
        for k, food in enumerate(foods):
            cap_sf = max(0.0, _clean_num(sc.get(food, 0.0), 0.0))
            coeff = {ei * K + k: 1.0 for ei in outs}
            if coeff:
                add_ub(coeff, cap_sf)

    Aeq = None if not beq else coo_matrix(
        (eq_v, (eq_i, eq_j)), shape=(len(beq), nv)
    ).tocsc()
    Aub = None if not bub else coo_matrix(
        (ub_v, (ub_i, ub_j)), shape=(len(bub), nv)
    ).tocsc()

    bounds = []
    for ei, e in enumerate(edges):
        cap_e = max(0.0, _clean_num(e.get("cap", 1e12), 1e12))
        for k in range(K):
            bounds.append((0.0, cap_e))

    try:
        res = linprog(
            c,
            A_ub=Aub,
            b_ub=None if not bub else np.array(bub, dtype=float),
            A_eq=Aeq,
            b_eq=None if not beq else np.array(beq, dtype=float),
            bounds=bounds,
            method="highs"
        )
    except Exception:
        return None

    if not getattr(res, "success", False) or getattr(res, "x", None) is None:
        return None

    flows = [[0.0] * K for _ in range(E)]
    for ei in range(E):
        for k in range(K):
            val = float(res.x[ei * K + k])
            flows[ei][k] = max(0.0, val)
    return flows


def greedy_flows(d, x):
    K = d["K"]
    foods = d["foods"]
    sources = d["sources"]
    demand_nodes = d["demand_nodes"]
    demand_vals = d["demand_vals"]
    edges = d["edges"]
    E = len(edges)
    days = d["days"]
    gamma = d["gamma"]

    out_edges = {}
    for ei, e in enumerate(edges):
        out_edges.setdefault(e["from"], []).append(ei)

    flows = [[0.0] * K for _ in range(E)]
    arc_used = [0.0] * E
    proc_used = {s: {food: 0.0 for food in foods} for s in sources}
    arc_cap = [max(0.0, _clean_num(e.get("cap", 1e12), 1e12)) for e in edges]

    def shortest_path(start, target):
        dist = {start: 0.0}
        prev = {}
        prev_edge = {}
        pq = [(0.0, start)]
        while pq:
            du, u = heapq.heappop(pq)
            if du > dist.get(u, float("inf")) + 1e-12:
                continue
            if u == target:
                break
            for ei in out_edges.get(u, []):
                e = edges[ei]
                v = e["to"]
                rem = arc_cap[ei] - arc_used[ei]
                if rem <= 1e-9:
                    continue
                nd = du + _clean_num(e.get("cost", 0.0), 0.0)
                if nd < dist.get(v, float("inf")) - 1e-12:
                    dist[v] = nd
                    prev[v] = u
                    prev_edge[v] = ei
                    heapq.heappush(pq, (nd, v))
        if target not in dist:
            return None, None
        path = []
        cur = target
        while cur != start:
            if cur not in prev_edge:
                return None, None
            ei = prev_edge[cur]
            path.append(ei)
            cur = prev[cur]
        path.reverse()
        return path, dist[target]

    # Process foods with largest aggregate demand first.
    food_need_total = []
    for k in range(K):
        tot = 0.0
        for node in demand_nodes:
            tot += demand_vals.get(node, 0.0) * x[k] * days / gamma
        food_need_total.append((tot, k))
    food_need_total.sort(reverse=True)

    for _, k in food_need_total:
        food = foods[k]
        for node in demand_nodes:
            need = demand_vals.get(node, 0.0) * x[k] * days / gamma
            guard = 0
            while need > 1e-7 and guard < 500:
                guard += 1
                best = None
                for s in sources:
                    sc = d["proc_cap"].get(s, {})
                    cap_sf = max(0.0, _clean_num(sc.get(food, 0.0), 0.0)) if isinstance(sc, dict) else 0.0
                    rem_proc = cap_sf - proc_used[s][food]
                    if rem_proc <= 1e-9:
                        continue
                    path, tcost = shortest_path(s, node)
                    if path is None:
                        continue
                    sd = d["proc_price"].get(s, {})
                    pprice = _clean_num(sd.get(food, 1e6), 1e6) if isinstance(sd, dict) else 1e6
                    total_cost = tcost + pprice
                    if best is None or total_cost < best[0]:
                        amount_path = rem_proc
                        for ei in path:
                            amount_path = min(amount_path, arc_cap[ei] - arc_used[ei])
                        if amount_path > 1e-9:
                            best = (total_cost, s, path, amount_path)
                if best is None:
                    break
                _, s, path, cap_path = best
                take = min(need, cap_path)
                if take <= 1e-9:
                    break
                need -= take
                proc_used[s][food] += take
                for ei in path:
                    flows[ei][k] += take
                    arc_used[ei] += take
    return flows


def optimize_basket_penalty(d, seed_x=None):
    if np is None:
        return seed_x
    K = d["K"]
    foods = d["foods"]
    lb_l, ub_l, fixed_flags = get_food_bounds(d)
    lb = np.array(lb_l, dtype=float)
    ub = np.array(ub_l, dtype=float)
    mid = 0.5 * (lb + ub)

    if seed_x is not None:
        best = np.clip(np.array(seed_x, dtype=float), lb, ub)
    else:
        best = mid.copy()

    W = np.array(d["weights"], dtype=float) if d["R"] > 0 else np.zeros((0, K), dtype=float)
    b = np.array(d["bias"], dtype=float) if d["R"] > 0 else np.zeros(0, dtype=float)
    outw = np.array(d["output_weights"], dtype=float) if d["R"] > 0 else np.zeros(0, dtype=float)
    out_bias = d["output_bias"]
    pre_lo = d["pre_lo"]
    pre_hi = d["pre_hi"]
    min_score = d["minimum_score"]

    groups = []
    f_index = {f: k for k, f in enumerate(foods)}
    for _, info in d["groups"].items():
        if not isinstance(info, dict):
            continue
        gf = _as_list(info.get("foods"))
        if not gf:
            continue
        idxs = [f_index[str(f)] for f in gf if str(f) in f_index]
        if idxs:
            groups.append((
                idxs,
                _clean_num(info.get("min", 0.0), 0.0),
                _clean_num(info.get("max", 1e12), 1e12)
            ))

    nutrients = list(d["requirement"].keys())
    nut_mat = np.zeros((len(nutrients), K), dtype=float)
    req_vec = np.zeros(len(nutrients), dtype=float)
    for ni, nutrient in enumerate(nutrients):
        req_vec[ni] = _clean_num(d["requirement"].get(nutrient, 0.0), 0.0)
        for k, food in enumerate(foods):
            fd = d["nutrition"].get(food, {})
            nut_mat[ni, k] = _clean_num(fd.get(nutrient, 0.0), 0.0) if isinstance(fd, dict) else 0.0

    def penalty(xv):
        pen = 0.0
        for idxs, gmin, gmax in groups:
            sm = float(np.sum(xv[idxs]))
            scale = max(1.0, abs(gmin), abs(gmax) if gmax < 1e11 else 0.0)
            if sm < gmin:
                pen += 10.0 * (gmin - sm) / scale
            if sm > gmax and gmax < 1e11:
                pen += 10.0 * (sm - gmax) / scale

        if len(nutrients) > 0:
            totals = nut_mat.dot(xv)
            for ni in range(len(nutrients)):
                if totals[ni] < req_vec[ni]:
                    pen += 10.0 * (req_vec[ni] - totals[ni]) / max(1.0, abs(req_vec[ni]))

        if W.shape[0] > 0:
            s = W.dot(xv) + b
            for r in range(len(s)):
                if s[r] < pre_lo[r]:
                    pen += 8.0 * (pre_lo[r] - s[r]) / max(1.0, abs(pre_lo[r]))
                if s[r] > pre_hi[r]:
                    pen += 8.0 * (s[r] - pre_hi[r]) / max(1.0, abs(pre_hi[r]))
            active = np.maximum(s, 0.0)
            score = float(out_bias + outw.dot(active))
            if score < min_score:
                pen += 1000.0 * (min_score - score)
        else:
            if out_bias < min_score:
                pen += 1000.0 * (min_score - out_bias)
        return float(pen)

    best_pen = penalty(best)
    rng = random.Random(12345)
    fracs = [0.001, 0.003, 0.01, 0.03, 0.08, 0.20, -0.001, -0.003, -0.01, -0.03, -0.08, -0.20]

    restarts = 3
    for restart in range(restarts):
        if restart == 0:
            xv = best.copy()
        else:
            xv = best.copy()
            for k in range(K):
                if fixed_flags[k]:
                    continue
                span = max(1.0, ub[k] - lb[k])
                xv[k] += rng.uniform(-0.15, 0.15) * span
            xv = np.clip(xv, lb, ub)
        cur_pen = penalty(xv)

        for it in range(70):
            improved = False
            for k in range(K):
                if fixed_flags[k]:
                    continue
                span = max(1.0, ub[k] - lb[k])
                old = xv[k]
                for fr in fracs:
                    nv = min(ub[k], max(lb[k], old + fr * span))
                    if abs(nv - old) < 1e-12:
                        continue
                    xv[k] = nv
                    p = penalty(xv)
                    if p < cur_pen - 1e-10:
                        cur_pen = p
                        old = nv
                        improved = True
                    else:
                        xv[k] = old
            if cur_pen < best_pen - 1e-10:
                best_pen = cur_pen
                best = xv.copy()
            if not improved or best_pen < 1e-6:
                break
        if best_pen < 1e-6:
            break

    return [float(max(lb[k], min(ub[k], best[k]))) for k in range(K)]


def fallback_solve(d):
    x = solve_basket_lp(d)
    if x is None:
        lb, ub, fixed_flags = get_food_bounds(d)
        x = [(lb[k] + ub[k]) * 0.5 for k in range(d["K"])]
    try:
        x = optimize_basket_penalty(d, x)
    except Exception:
        pass

    flows = solve_flows_lp(d, x)
    if flows is None:
        try:
            flows = greedy_flows(d, x)
        except Exception:
            flows = [[0.0] * d["K"] for _ in d["edges"]]
    return x, flows


def build_output(d, x, flows):
    K = d["K"]
    foods = d["foods"]
    sources = d["sources"]
    edges = d["edges"]
    E = len(edges)

    if flows is None:
        flows = [[0.0] * K for _ in range(E)]
    if x is None:
        x = [0.0] * K

    # Clamp and clean.
    for k in range(K):
        x[k] = max(0.0, _clean_num(x[k], 0.0))
    for ei in range(E):
        for k in range(K):
            flows[ei][k] = max(0.0, _clean_num(flows[ei][k], 0.0))

    score, s_vals, a_vals = network_eval(d, x)

    procurement = {}
    for s in sources:
        procurement[s] = {}
        for food in foods:
            procurement[s][food] = 0.0

    for ei, e in enumerate(edges):
        u = e["from"]
        if u in procurement:
            for k, food in enumerate(foods):
                procurement[u][food] += flows[ei][k]

    proc_cost = 0.0
    for s in sources:
        sd = d["proc_price"].get(s, {})
        if not isinstance(sd, dict):
            sd = {}
        for food in foods:
            amt = procurement[s].get(food, 0.0)
            price = _clean_num(sd.get(food, 0.0), 0.0)
            proc_cost += amt * price

    transport_cost = 0.0
    for ei, e in enumerate(edges):
        cost = _clean_num(e.get("cost", 0.0), 0.0)
        for k in range(K):
            transport_cost += flows[ei][k] * cost

    total_cost = proc_cost + transport_cost

    basket = {}
    for k, food in enumerate(foods):
        basket[food] = float(x[k])

    flows_matrix = []
    for ei in range(E):
        flows_matrix.append([float(flows[ei][k]) for k in range(K)])

    procurement_out = {}
    for s in sources:
        procurement_out[s] = {}
        for food in foods:
            procurement_out[s][food] = float(procurement[s].get(food, 0.0))

    edge_order = [
        {"from": str(e["from"]), "to": str(e["to"])}
        for e in edges
    ]

    delta = [1 if s_vals[r] >= 0.0 else 0 for r in range(len(s_vals))]

    decisions = {
        "food_order": foods,
        "basket_g": basket,
        "basket_units": "grams per person per day",
        "edge_order": edge_order,
        "flows_t": flows_matrix,
        "flows_units": "metric tons over the planning horizon",
        "procurement_t": procurement_out,
        "procurement_units": "metric tons over the planning horizon",
        "palatability_score": float(_clean_num(score, 0.0)),
        "minimum_score": float(d["minimum_score"]),
        "network_intermediate": {
            "raw_responses": [float(_clean_num(v, 0.0)) for v in s_vals],
            "activations": [float(_clean_num(v, 0.0)) for v in a_vals],
            "active_indicator": delta,
            "layer_index_note": "hidden unit order as supplied in the instance network"
        },
        "objective": float(_clean_num(total_cost, 0.0)),
        "cost_breakdown": {
            "procurement": float(_clean_num(proc_cost, 0.0)),
            "transport": float(_clean_num(transport_cost, 0.0))
        }
    }

    return {
        "decisions": decisions,
        "instance_sha256": INSTANCE_SHA256,
        "objective": float(_clean_num(total_cost, 0.0))
    }


def solve(instance_path, output_path):
    started = time.time()
    seconds_left = 3600
    try:
        seconds_left = int(os.environ.get("ORTOPIA_SECONDS_LEFT", "3600"))
    except Exception:
        seconds_left = 3600

    with open(instance_path, "r", encoding="utf-8") as f:
        inst = json.load(f)

    d = parse_instance(inst)

    # Reserve ample time for output generation.
    elapsed = time.time() - started
    available = max(10.0, float(seconds_left) - elapsed - 120.0)
    time_limit = max(5.0, min(available, 3400.0))

    result = None
    if milp is not None:
        try:
            result = solve_milp(d, time_limit)
        except Exception:
            traceback.print_exc(file=sys.stderr)
            result = None

    if result is None:
        try:
            x, flows = fallback_solve(d)
        except Exception:
            traceback.print_exc(file=sys.stderr)
            K = d["K"]
            E = len(d["edges"])
            lb, ub, _ = get_food_bounds(d)
            x = [0.5 * (lb[k] + ub[k]) for k in range(K)]
            flows = [[0.0] * K for _ in range(E)]
    else:
        x, flows = result

    out = build_output(d, x, flows)
    with open(output_path, "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, indent=2, allow_nan=False)


def main():
    if len(sys.argv) < 3:
        sys.exit(1)
    instance_path = sys.argv[1]
    output_path = sys.argv[2]
    try:
        solve(instance_path, output_path)
    except Exception:
        traceback.print_exc(file=sys.stderr)
        # Last-resort complete JSON so the submission remains parseable.
        fallback = {
            "decisions": {
                "basket_g": {},
                "flows_t": [],
                "procurement_t": {},
                "palatability_score": 0.0,
                "network_intermediate": {
                    "raw_responses": [],
                    "activations": [],
                    "active_indicator": []
                },
                "objective": 0.0
            },
            "instance_sha256": INSTANCE_SHA256,
            "objective": 0.0
        }
        try:
            with open(output_path, "w", encoding="utf-8") as f:
                json.dump(fallback, f, ensure_ascii=False, indent=2, allow_nan=False)
        except Exception:
            pass
        sys.exit(1)


if __name__ == "__main__":
    main()
