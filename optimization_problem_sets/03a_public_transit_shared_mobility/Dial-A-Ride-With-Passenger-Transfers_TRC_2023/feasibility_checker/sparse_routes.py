"""Check the two-leg transfer model with an explicit sparse arc decision.

All primary variables are supplied. The four arc residuals (sig, sigp, s, st)
are determined uniquely by C6b, C9e, C7c/C7d and C9a. Reconstruct and bound
them on every arc, including unused arcs, without building a second MIP.
"""
import math
import numpy as np


def check(data, candidate, solver):
    solver.validate_model_data(data)
    params = data["instances"][0]["parameters"]
    try:
        return _check(params, candidate)
    except (ValueError, TypeError, KeyError, ArithmeticError, IndexError) as exc:
        return {"passed": False, "violation": str(exc)[:220]}


def _check(d, candidate):
    n, k, cap, big = d["n"], d["K"], d["Q_k"], d["M"]
    start, hub_in, hub_out, end = 0, 2*n + 1, 2*n + 2, 2*n + 3
    stops = end + 1
    shape = (stops, k)
    pickup = slice(1, n+1)
    delivery = slice(n+1, 2*n+1)
    visited = slice(1, 2*n+1)
    tol = 1e-5
    checks = 0

    def require(test, label):
        if not test:
            raise ValueError(label)

    def le(left, right, label):
        nonlocal checks
        ok = np.less_equal(left, np.asarray(right) + tol)
        checks += int(np.size(ok))
        require(np.all(ok), label)

    def eq(left, right, label):
        le(np.abs(np.asarray(left) - right), 0, label)

    p = candidate["darpi_sparse"]
    names = {"x", "eta", "the", "etat", "thet", "u", "p", "nu", "tau",
             "w", "z", "r", "ut", "pt", "g", "dl", "d"}
    require(set(p) == names and set(candidate) <= {"darpi_sparse", "objective_value", "problem_id",
            "instance_sha256", "instance_id"}, "Unexpected or missing decision fields")

    def array(name, dims, binary=False, lower=0):
        values = np.asarray(p[name])
        require(values.shape == dims and values.dtype.kind in "uif" and np.isfinite(values).all(), name)
        a = values.astype(float)
        if binary:
            require(np.all((a == 0) | (a == 1)), name + " binary")
        le(lower, a, name + " lower bound")
        return a

    eta, theta = (array(name, (n, k), True) for name in ("eta", "the"))
    drop, take = (array(name, (k,), True) for name in ("etat", "thet"))
    u, perceived, load, excess = (array(name, shape) for name in ("u", "p", "nu", "g"))
    delta, factor = array("dl", shape, True), array("d", shape, lower=1)
    tau, w = (array(name, (k,)) for name in ("tau", "w"))
    z, ride = (array(name, (n,)) for name in ("z", "r"))
    ut, pt = (array(name, (2*n,)) for name in ("ut", "pt"))
    q, early, late = np.zeros(stops), np.zeros(stops), np.zeros(stops)
    for i, req in enumerate(d["passenger_requests"], 1):
        q[i] = q[i+n] = req["q_i"]
        early[i], late[i] = req["e_i_pickup"], req["l_i_pickup"]
        early[i+n], late[i+n] = req["e_i_delivery"], req["l_i_delivery"]
    for i in (start, hub_in, hub_out, end):
        early[i], late[i] = d["virtual_node_time_windows"][str(i)]
    le(early[:, None], u, "Time window lower")
    le(u, late[:, None], "Time window upper")
    le(load, cap, "Capacity bound")
    ids = np.arange(stops)
    for row in d["node_list"]:
        if row["type"] == "depot":
            ids[start] = ids[end] = row["id"]
        elif row["type"] == "interchange":
            ids[hub_in] = ids[hub_out] = row["id"]
    times = np.asarray(d["t_ij"], dtype=float)
    a, b = np.asarray(d["A"], dtype=int).T
    position = {(i, j): row for row, (i, j) in enumerate(d["A"])}
    x = np.zeros((len(a), k), dtype=np.uint8)
    obj = []
    require(isinstance(p["x"], list), "Expected selected arc triples")
    for i, j, vehicle in p["x"]:
        require(all(type(t) is int for t in (i, j, vehicle)) and 0 <= vehicle < k, "Arc index")
        r = position[i, j]
        require(not x[r, vehicle], "Duplicate active arc")
        x[r, vehicle] = 1
        obj.append(float(d["c_ijk"][str(vehicle)][str(i)][str(j)]))
    incoming, outgoing = np.zeros(shape), np.zeros(shape)
    np.add.at(incoming, b, x)
    np.add.at(outgoing, a, x)
    eq(outgoing[visited].sum(axis=1), 1, "C1")
    pick_load = q[pickup] @ outgoing[pickup]
    deliver_load = q[delivery] @ outgoing[delivery]
    le(pick_load, cap, "C2P")
    le(deliver_load, cap, "C2D")
    eq(outgoing[[start, hub_out]], 1, "C3 departures")
    eq(incoming[[hub_in, end]], 1, "C3 arrivals")
    eq(incoming[visited], outgoing[visited], "C3 flow")
    tighten_min, tighten_max = np.zeros(shape), np.zeros(shape)
    for lo in range(0, len(a), 4096):
        section = slice(lo, lo+4096)
        i, j = a[section], b[section]
        travel = times[ids[i], ids[j]][:, None]
        rev = times[ids[j], ids[i]]
        active = x[section]
        gap = big * (1.0 - active)
        le(u[i] + travel, u[j] + gap, "C4")
        np.add.at(tighten_min, j, np.maximum(0, early[i] + rev - early[j])[:, None] * active)
        np.add.at(tighten_max, i, np.maximum(0, late[i] + travel[:, 0] - late[j])[:, None] * active)
        mask = (j >= 1) & (j <= 2*n)
        dest = j[mask]
        le(np.abs(u[dest] - ut[dest-1, None]), gap[mask], "C6b-C6d")
        change = np.where(i <= n, q[j], -q[j])
        le(np.abs(load[i] + change[:, None] - load[j]), gap, "C7c-C7f")
        st = u[j] + perceived[i] - u[i] + travel * (factor[i] - 1) - perceived[j]
        le(np.abs(st), gap, "C9a-C9c")
        le(np.abs(perceived[dest] - pt[dest-1, None]), gap[mask], "C9e")
    le(early[visited, None] + tighten_min[visited], u[visited], "C4tL")
    le(u[visited], late[visited, None] + tighten_max[visited], "C4tU")
    eq(eta - theta, outgoing[pickup] - outgoing[delivery], "C5a")
    le(eta + theta, 1, "C5b")
    for bits, flag in ((eta, drop), (theta, take)):
        le(bits.sum(axis=0) / big, flag, "C5c/C5e")
        le(flag, bits.sum(axis=0), "C5d/C5f")
    eq(tau, u[hub_in] + d["alpha"]*drop + d["beta"]*(q[pickup] @ eta), "C5g")
    le(tau, w, "C5h")
    eq(u[hub_out], w + d["alpha"]*take + d["beta"]*(q[pickup] @ theta), "C5i")
    le(z[:, None] - big * (1 - theta), w, "C5j")
    le(tau - big * (1 - eta), z[:, None], "C5k")
    le(u[hub_in] - u[start], d["T_k"], "C5l")
    le(u[end] - u[hub_out], d["T_k"], "C5m")
    le(ride, d["L"], "C6a")
    eq(load[start], 0, "C7a")
    eq(load[hub_out], deliver_load, "C7b")
    residual = load - d["rho"] * cap
    le(residual, excess, "C8a")
    le(excess, residual + big*delta, "C8b")
    le(excess, big*(1-delta), "C8c")
    eq(factor, 1 + d["gamma"]*excess, "C8d")
    eq(perceived[hub_out], u[hub_out] + perceived[hub_in] - u[hub_in], "C9d")
    eq(ride, pt[n:] - pt[:n], "C9f")
    eq(perceived[start], u[start], "Initial perceived time")
    cost = math.fsum(obj)
    if "objective_value" in candidate:
        eq(cost, float(candidate["objective_value"]), "Travel objective")
    return {"passed": True, "objective_recomputed": cost, "scalar_checks": checks,
            "arc_vehicle_pairs": int(x.size), "method": "Full C1-C9 replay with exact residual reconstruction"}

