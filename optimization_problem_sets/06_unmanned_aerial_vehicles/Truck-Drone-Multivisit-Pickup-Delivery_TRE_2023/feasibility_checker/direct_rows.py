"""Evaluate the original truck and drone model directly on supplied values.

Each model row is expanded over the same index sets as solver_repaired.solve.
No optimization, model materialization or default decision values are used.
"""
import math
from types import SimpleNamespace
from generic_checks import candidate_values


def replay(ctx):
    data = ctx["data"]
    tolerance = 1e-5
    counts = {"linear": 0, "quadratic": 0, "domain": 0}
    bindings = {}
    failures = []
    max_violation = 0.0
    failed_checks = 0

    def check(lhs, sense, rhs, name, kind="linear"):
        nonlocal max_violation, failed_checks
        counts[kind] += 1
        if not (math.isfinite(lhs) and math.isfinite(rhs)):
            raise ValueError("Nonfinite residual for " + name)
        delta = lhs - rhs
        error = abs(delta) if sense == "=" else delta if sense == "<=" else -delta
        max_violation = max(max_violation, error)
        if error > tolerance:
            failed_checks += 1
            if len(failures) < 20:
                failures.append(dict(name=name, violation=error, sense=sense, lhs=lhs, rhs=rhs))

    def declare(keys, name, lb=0.0, ub=None, binary=False):
        group = {}
        for key in keys:
            label = name + "[" + ",".join(map(str, key)) + "]"
            bindings[label] = group, key, lb, 1.0 if binary else ub, binary
        return group

    # Compute model parameters and all domains before aligning the submission.
    inst = data['instance_data']
    vspec = data['vehicle_and_drone_specifications']
    d_spec = vspec['drone']
    t_spec = vspec['truck']
    tp = vspec['time_parameters']
    Q = t_spec['Q']['value']
    vT = t_spec['v_T']['value']
    cT = t_spec['c_T']['value']
    c0 = t_spec['c_0']['value']
    w0 = d_spec['w_0']['value']
    W = d_spec['W']['value']
    alpha = d_spec['alpha']['value']
    E = d_spec['E']['value']
    P = d_spec['P']['value']
    cF = d_spec['c_F']['value']
    vD = d_spec['speed_full']['value']
    BR = tp['BR']['value']
    u_t_d = tp['u_i_delivery']['value']
    u_t_p = tp['u_i_pickup']['value']
    u_d_d = tp['u_prime_i_delivery']['value']
    u_d_p = tp['u_prime_i_pickup']['value']
    depot = inst['depot']
    customers = inst['customers']
    n = len(customers)
    K = inst['num_vehicle_pairs']
    Kset = list(range(K))
    N = list(range(n + 2))
    N_o = list(range(n + 1))
    N_e = list(range(1, n + 2))
    N_c = list(range(1, n + 1))
    N_c_set = set(N_c)
    dd = {0: 0.0, n + 1: 0.0}
    pp = {0: 0.0, n + 1: 0.0}
    u_serv = {0: 0.0, n + 1: 0.0}
    u_prim = {0: 0.0, n + 1: 0.0}
    N_d = []
    N_nd = []
    for idx, c in enumerate(customers):
        i = idx + 1
        if c['truck_only']:
            dd[i] = c['d_i_truck_only']
            pp[i] = 0.0
            N_nd.append(i)
        else:
            dd[i] = c['d_i']
            pp[i] = c['p_i']
            if dd[i] <= W and pp[i] <= W:
                N_d.append(i)
            else:
                N_nd.append(i)
        u_serv[i] = (u_t_d if dd[i] > 0 else 0.0) + (u_t_p if pp[i] > 0 else 0.0)
        u_prim[i] = (u_d_d if dd[i] > 0 else 0.0) + (u_d_p if pp[i] > 0 else 0.0)
    N_d_set = set(N_d)
    cx = {0: depot['x_coordinate'], n + 1: depot['x_coordinate']}
    cy = {0: depot['y_coordinate'], n + 1: depot['y_coordinate']}
    for idx, c in enumerate(customers):
        cx[idx + 1] = c['x_coordinate']
        cy[idx + 1] = c['y_coordinate']
    dist = {}
    for i in N:
        for j in N:
            if i != j:
                dist[i, j] = math.hypot(cx[i] - cx[j], cy[i] - cy[j])
    A = [(i, j) for i in N_o for j in N_e if i != j]
    A_set = set(A)
    truckdist = {(i, j): abs(cx[i] - cx[j]) + abs(cy[i] - cy[j]) for i, j in A}
    M_big = M_energy_prop = M_energy_cap = M_payload = M_truck_load = data['common_M']
    if not all((math.isfinite(float(v)) and v > 0 for v in (M_big, P, vT, Q, W, E))):
        raise ValueError('Finite positive common M, power, speed and capacities are required')
    M_energy = max((alpha * (w0 + W) * dist[i, j] for i, j in A))
    akeys = [(k, i, j) for k in Kset for i, j in A]
    ckeys = [(k, i) for k in Kset for i in N_c]
    nkeys = [(k, i) for k in Kset for i in N]
    x0 = declare(akeys, binary=True, name='x0')
    x1 = declare(akeys, binary=True, name='x1')
    x2 = declare(akeys, binary=True, name='x2')
    z1 = declare(ckeys, binary=True, name='z1')
    z2 = declare(ckeys, binary=True, name='z2')
    s1 = declare(nkeys, lb=0.0, name='s1')
    s1p = declare(nkeys, lb=0.0, name='s1p')
    s2 = declare(nkeys, lb=0.0, name='s2')
    s2p = declare(nkeys, lb=0.0, name='s2p')
    earc = declare(akeys, lb=0.0, name='earc')
    enode = declare(nkeys, lb=0.0, ub=E, name='enode')
    thov = declare(ckeys, lb=0.0, name='thov')
    tind = declare(ckeys, binary=True, name='tind')
    wpay = declare(nkeys, lb=0.0, ub=W, name='wpay')
    wdpay = declare(nkeys, lb=0.0, ub=W, name='wdpay')
    vload = declare(nkeys, lb=0.0, ub=Q, name='vload')
    lmtz = declare(ckeys, lb=1.0, ub=n, name='lmtz')
    thz1 = declare(ckeys, lb=0.0, name='thz1')
    flight_time = declare(akeys, lb=0, ub=E / P, name='flight_time')

    # Reuse the standard alignment and conflict checks, in creation order.
    descriptor = SimpleNamespace(getVars=lambda: (SimpleNamespace(VarName=n) for n in bindings))
    submitted, source = candidate_values(ctx, descriptor, ctx["candidate"])
    for position, (name, (group, key, lb, ub, binary)) in enumerate(bindings.items()):
        value = float(submitted[name] if isinstance(submitted, dict) else submitted[position])
        if not math.isfinite(value):
            raise ValueError("Nonfinite value for " + name)
        bounds = max(0.0, lb - value, value - ub if ub is not None else 0.0)
        check(bounds, "=", 0.0, name + ":bounds", "domain")
        if binary:
            check(value, "=", round(value), name + ":integer", "domain")
            check(min(abs(value), abs(value - 1.0)), "=", 0.0, name + ":binary", "domain")
        group[key] = value

    # The same per-vehicle drone sum recurs in every load propagation row.
    drone_out = {(k, j): math.fsum((x2[k, j, jj] for jj in N_d if jj != j and (j, jj) in A_set)) for k in Kset for j in N_c}
    for k, i, j in akeys:
        check(flight_time[k, i, j], '=', earc[k, i, j] / P, f'source_flight_time_{k}_{i}_{j}')
    obj_truck = cT * math.fsum((truckdist[i, j] * (x0[k, i, j] + x1[k, i, j]) for k in Kset for i, j in A if not (i == 0 and j == n + 1)))
    obj_earc = cF * math.fsum((earc[k, i, j] for k in Kset for i, j in A))
    obj_eserv = cF * P * math.fsum((z2[k, i] * u_prim[i] for k in Kset for i in N_d))
    obj_ehov = cF * P * math.fsum((thov[k, i] for k in Kset for i in N_c))
    obj_fix = c0 * math.fsum((1 - x0[k, 0, n + 1] for k in Kset))
    objective = obj_truck + obj_earc + obj_eserv + obj_ehov + obj_fix
    for k in Kset:
        check(math.fsum((x0[k, 0, j] + x1[k, 0, j] for j in N_e if (0, j) in A_set)), '=', 1, f'c2a_dep_{k}')
        check(math.fsum((x0[k, i, n + 1] + x1[k, i, n + 1] for i in N_o if (i, n + 1) in A_set)), '=', 1, f'c2a_ret_{k}')
    for k in Kset:
        check(math.fsum((x0[k, 0, j] + x2[k, 0, j] for j in N_e if (0, j) in A_set)), '=', 1, f'c2b_dep_{k}')
        check(math.fsum((x0[k, i, n + 1] + x2[k, i, n + 1] for i in N_o if (i, n + 1) in A_set)), '=', 1, f'c2b_ret_{k}')
    for i, j in A:
        if not (i == 0 and j == n + 1):
            check(math.fsum((x0[k, i, j] + x1[k, i, j] + x2[k, i, j] for k in Kset)), '<=', 1, f'c3_{i}_{j}')
    for j in N_c:
        for k in Kset:
            check(math.fsum((x0[k, i, j] + x1[k, i, j] for i in N_o if i != j and (i, j) in A_set)), '=', z1[k, j], f'c4a_in_{j}_{k}')
            check(math.fsum((x0[k, j, i] + x1[k, j, i] for i in N_e if i != j and (j, i) in A_set)), '=', z1[k, j], f'c4a_out_{j}_{k}')
    for j in N_c:
        for k in Kset:
            check(math.fsum((x0[k, i, j] + x2[k, i, j] for i in N_o if i != j and (i, j) in A_set)), '=', math.fsum((x0[k, j, i] + x2[k, j, i] for i in N_e if i != j and (j, i) in A_set)), f'c4b_{j}_{k}')
    for j in N_d:
        for k in Kset:
            check(2 * z2[k, j], '<=', math.fsum((x2[k, i, j] for i in N_o if i != j and (i, j) in A_set)) + math.fsum((x2[k, j, i] for i in N_e if i != j and (j, i) in A_set)), f'c5a_{j}_{k}')
    for j in N_c:
        check(math.fsum((z1[k, j] + z2[k, j] for k in Kset)), '=', 1, f'c5b_{j}')
    for j in N_nd:
        check(math.fsum((z1[k, j] for k in Kset)), '=', 1, f'c5c_{j}')
        for k in Kset:
            check(z2[k, j], '=', 0, f'c5c_z2_{j}_{k}')
    for i in N_c:
        for k in Kset:
            check(z1[k, i], '>=', math.fsum((x2[k, i, j] for j in N_e if j != i and (i, j) in A_set)) - z2[k, i], f'c5d_{i}_{k}')
    for i in N_c:
        for k in Kset:
            check(z1[k, i], '>=', math.fsum((x2[k, j, i] for j in N_o if j != i and (j, i) in A_set)) - z2[k, i], f'c5e_{i}_{k}')
    for i in N_o:
        for j in N_c:
            if (i, j) in A_set:
                for k in Kset:
                    check(z2[k, j], '>=', x2[k, i, j] + math.fsum((x0[k, i, jp] for jp in N_e if jp != i and (i, jp) in A_set)) + math.fsum((x1[k, i, jp] for jp in N_e if jp != i and (i, jp) in A_set)) - 1, f'c5f_{i}_{j}_{k}')
    for i in N_c:
        check(math.fsum((x2[k, i, j] for k in Kset for j in N_e if j != i and (i, j) in A_set)), '<=', 1, f'c6a_{i}')
    for i in N_c:
        check(math.fsum((x2[k, j, i] for k in Kset for j in N_o if j != i and (j, i) in A_set)), '<=', 1, f'c6b_{i}')
    for k in Kset:
        for i, j in A:
            tt = truckdist[i, j] / vT
            check(s1[k, j], '>=', s1p[k, i] + tt - M_big * (1 - x0[k, i, j] - x1[k, i, j]), f'c7aL_{k}_{i}_{j}')
            check(s1[k, j], '<=', s1p[k, i] + tt + M_big * (1 - x0[k, i, j] - x1[k, i, j]), f'c7aU_{k}_{i}_{j}')
    for i in N_c:
        for k in Kset:
            check(s1p[k, i], '>=', s1[k, i] + u_serv[i] * z1[k, i] + BR * math.fsum((x2[k, j, i] for j in N_d if j != i and (j, i) in A_set)), f'c7b_{i}_{k}')
    for k in Kset:
        for i, j in A:
            check(s2[k, j], '>=', s2p[k, i] + flight_time[k, i, j] - M_big * (1 - x2[k, i, j]), f'c7cL_{k}_{i}_{j}')
            check(s2[k, j], '<=', s2p[k, i] + flight_time[k, i, j] + M_big * (1 - x2[k, i, j]), f'c7cU_{k}_{i}_{j}')
    for i in N_d:
        for k in Kset:
            check(s2p[k, i], '>=', s2[k, i] + u_prim[i] - M_big * (1 - z2[k, i]), f'c7dL_{i}_{k}')
            check(s2p[k, i], '<=', s2[k, i] + u_prim[i] + M_big * (1 - z2[k, i]), f'c7dU_{i}_{k}')
    for i in N_c:
        for k in Kset:
            check(s2p[k, i], '>=', s2[k, i] + BR - M_big * (3 - math.fsum((x1[k, j, i] for j in N_o if j != i and (j, i) in A_set)) - math.fsum((x2[k, j, i] for j in N_d if j != i and (j, i) in A_set)) - math.fsum((x2[k, i, j] for j in N_d if j != i and (i, j) in A_set))), f'c7e_{i}_{k}')
    for i in N_c:
        for k in Kset:
            check(s2[k, i], '>=', s2p[k, i] - M_big * (3 - math.fsum((x0[k, j, i] for j in N_o if j != i and (j, i) in A_set)) - math.fsum((x2[k, i, j] for j in N_d if j != i and (i, j) in A_set)) - math.fsum((x2[k, j, i] for j in N_d if j != i and (j, i) in A_set))), f'c7f_{i}_{k}')
    for i in N_o:
        for k in Kset:
            check(s1p[k, i], '>=', s2p[k, i] - M_big * (2 - math.fsum((x0[k, i, j] for j in N_e if j != i and (i, j) in A_set)) - math.fsum((x1[k, i, j] for j in N_e if j != i and (i, j) in A_set)) - math.fsum((x2[k, i, j] for j in N_d if j != i and (i, j) in A_set))), f'c7g_{i}_{k}')
    for i in N_c:
        for k in Kset:
            check(s2p[k, i], '>=', s1[k, i] + BR * math.fsum((x2[k, j, i] for j in N_d if j != i and (j, i) in A_set)) - M_big * (2 - z1[k, i] - math.fsum((x2[k, i, j] for j in N_d if j != i and (i, j) in A_set))), f'c7h_{i}_{k}')
    for i in N_c:
        for k in Kset:
            check(s1p[k, i], '>=', s2[k, i] + BR - M_big * (2 - math.fsum((x2[k, j, i] for j in N_d if j != i and (j, i) in A_set)) - z1[k, i]), f'c7i_{i}_{k}')
    for k in Kset:
        for i, j in A:
            check(earc[k, i, j], '<=', E * x2[k, i, j], f'c8a_{k}_{i}_{j}')
    for k in Kset:
        for i, j in A:
            ev = alpha * w0 * dist[i, j]
            ec = alpha * dist[i, j]
            check(earc[k, i, j], '>=', ev + ec * wpay[k, i] - M_energy * (1 - x2[k, i, j]), f'c8bL_{k}_{i}_{j}')
            check(earc[k, i, j], '<=', ev + ec * wpay[k, i], f'c8bU_{k}_{i}_{j}')
    hov_ub = E / P
    for j in N_c:
        for k in Kset:
            check(thov[k, j], '<=', hov_ub * tind[k, j], f'c9a_{j}_{k}')
    for j in N_c:
        for k in Kset:
            check(s1[k, j], '>=', s2[k, j] - M_big * (1 - tind[k, j]), f'c9b1_{j}_{k}')
            check(s1[k, j], '<=', s2[k, j] + M_big * tind[k, j], f'c9b2_{j}_{k}')
    for j in N_c:
        for k in Kset:
            check(thov[k, j], '>=', s1[k, j] - s2[k, j] - M_big * (1 - tind[k, j]), f'c9cL_{j}_{k}')
            check(thov[k, j], '<=', s1[k, j] - s2[k, j] + M_big * (1 - tind[k, j]), f'c9cU_{j}_{k}')
    for j in N_c:
        for k in Kset:
            check(thz1[k, j], '<=', hov_ub * z1[k, j], f'lz1_{j}_{k}')
            check(thz1[k, j], '<=', thov[k, j], f'lz2_{j}_{k}')
            check(thz1[k, j], '>=', thov[k, j] - hov_ub * (1 - z1[k, j]), f'lz3_{j}_{k}')
    for i in N_o:
        for k in Kset:
            check(enode[k, i], '<=', E * (2 - math.fsum((x0[k, i, j] for j in N_e if j != i and (i, j) in A_set)) - math.fsum((x1[k, i, j] for j in N_e if j != i and (i, j) in A_set)) - math.fsum((x2[k, i, j] for j in N_d if j != i and (i, j) in A_set))), f'c10_{i}_{k}')
    for i in N_o:
        for j in N_d:
            if i != j and (i, j) in A_set:
                for k in Kset:
                    check(enode[k, j], '>=', enode[k, i] + earc[k, i, j] + P * u_prim[j] - M_energy_prop * (2 - x2[k, i, j] - z2[k, j]), f'c11_{i}_{j}_{k}')
    for i_d in N_d:
        for j in N_e:
            if i_d != j and (i_d, j) in A_set:
                for k in Kset:
                    ti = math.fsum((x0[k, ip, j] + x1[k, ip, j] for ip in N_o if ip != j and (ip, j) in A_set))
                    ht = P * thz1[k, j] if j in N_c_set else 0
                    check(enode[k, i_d] + earc[k, i_d, j] + ht, '<=', E + M_energy_cap * (2 - x2[k, i_d, j] - ti), f'c12_{i_d}_{j}_{k}')
    for i in N_o:
        for k in Kset:
            le = math.fsum((x0[k, i, j] for j in N_e if j != i and (i, j) in A_set)) + math.fsum((x1[k, i, j] for j in N_e if j != i and (i, j) in A_set)) + math.fsum((x2[k, i, j] for j in N_d if j != i and (i, j) in A_set))
            check(wpay[k, i], '>=', wdpay[k, i] - W * (2 - le), f'c13aL_{i}_{k}')
            check(wpay[k, i], '<=', wdpay[k, i] + W * (2 - le), f'c13aU_{i}_{k}')
    for i_d in N_d:
        for j in N_e:
            if i_d != j and (i_d, j) in A_set:
                for k in Kset:
                    ti = math.fsum((x0[k, ip, j] + x1[k, ip, j] for ip in N_o if ip != j and (ip, j) in A_set))
                    check(wdpay[k, i_d], '<=', W * (2 - x2[k, i_d, j] - ti), f'c13b_{i_d}_{j}_{k}')
    for i in N_o:
        for j in N_d:
            if i != j and (i, j) in A_set:
                for k in Kset:
                    check(wdpay[k, j], '>=', wdpay[k, i] - dd[j] - M_payload * (2 - x2[k, i, j] - z2[k, j]), f'c13cL_{i}_{j}_{k}')
                    check(wdpay[k, j], '<=', wdpay[k, i] - dd[j] + M_payload * (2 - x2[k, i, j] - z2[k, j]), f'c13cU_{i}_{j}_{k}')
    for i in N_o:
        for j in N_d:
            if i != j and (i, j) in A_set:
                for k in Kset:
                    check(wpay[k, j], '>=', wpay[k, i] - dd[j] + pp[j] - M_payload * (2 - x2[k, i, j] - z2[k, j]), f'c13dL_{i}_{j}_{k}')
                    check(wpay[k, j], '<=', wpay[k, i] - dd[j] + pp[j] + M_payload * (2 - x2[k, i, j] - z2[k, j]), f'c13dU_{i}_{j}_{k}')
    for k in Kset:
        check(vload[k, 0], '<=', Q * math.fsum((x0[k, 0, j] + x1[k, 0, j] for j in N_c if (0, j) in A_set)), f'c14a_ub_{k}')
        check(vload[k, 0], '>=', math.fsum((dd[i] * z1[k, i] for i in N_c)) + math.fsum((dd[i] * z2[k, i] for i in N_d)) - wpay[k, 0] * math.fsum((x2[k, 0, i] for i in N_d if (0, i) in A_set)), f'c14a_lb_{k}', 'quadratic')
    for k in Kset:
        for i in N_o:
            for j in N_c:
                if i != j and (i, j) in A_set:
                    drone_in_j = drone_out[k, j]
                    drone_out_j = math.fsum((x2[k, jj, j] for jj in N_d if jj != j and (jj, j) in A_set))
                    check(vload[k, j], '>=', vload[k, i] + pp[j] - dd[j] - M_truck_load * (1 + drone_out_j + drone_in_j - x0[k, i, j] - x1[k, i, j]), f'c14bL_{k}_{i}_{j}')
                    check(vload[k, j], '<=', vload[k, i] + pp[j] - dd[j] + M_truck_load * (1 + drone_out_j + drone_in_j - x0[k, i, j] - x1[k, i, j]), f'c14bU_{k}_{i}_{j}')
    for k in Kset:
        for i in N_o:
            for j in N_c:
                if i != j and (i, j) in A_set:
                    drone_in_j = drone_out[k, j]
                    drone_out_j = math.fsum((x2[k, jj, j] for jj in N_d if jj != j and (jj, j) in A_set))
                    check(vload[k, j], '>=', vload[k, i] + pp[j] - dd[j] - wpay[k, j] - M_truck_load * (2 + drone_out_j - drone_in_j - x0[k, i, j]), f'c14cL_{k}_{i}_{j}')
                    check(vload[k, j], '<=', vload[k, i] + pp[j] - dd[j] - wpay[k, j] + M_truck_load * (2 + drone_out_j - drone_in_j - x0[k, i, j]), f'c14cU_{k}_{i}_{j}')
    for k in Kset:
        for ip in N_d:
            for i in N_o:
                for j in N_c:
                    if i != j and (i, j) in A_set and (ip != j) and ((ip, j) in A_set):
                        drone_out_j = drone_out[k, j]
                        check(vload[k, j], '>=', vload[k, i] + pp[j] - dd[j] + wpay[k, ip] - M_truck_load * (2 + drone_out_j - x2[k, ip, j] - x1[k, i, j]), f'c14dL_{k}_{ip}_{i}_{j}')
                        check(vload[k, j], '<=', vload[k, i] + pp[j] - dd[j] + wpay[k, ip] + M_truck_load * (2 + drone_out_j - x2[k, ip, j] - x1[k, i, j]), f'c14dU_{k}_{ip}_{i}_{j}')
    for k in Kset:
        for ip in N_d:
            for i in N_o:
                for j in N_c:
                    if i != j and (i, j) in A_set and (ip != j) and ((ip, j) in A_set):
                        drone_out_j = drone_out[k, j]
                        check(vload[k, j], '>=', vload[k, i] + pp[j] - dd[j] + wpay[k, ip] - wpay[k, j] - M_truck_load * (3 - x2[k, ip, j] - drone_out_j - x0[k, i, j] - x1[k, i, j]), f'c14eL_{k}_{ip}_{i}_{j}')
                        check(vload[k, j], '<=', vload[k, i] + pp[j] - dd[j] + wpay[k, ip] - wpay[k, j] + M_truck_load * (3 - x2[k, ip, j] - drone_out_j - x0[k, i, j] - x1[k, i, j]), f'c14eU_{k}_{ip}_{i}_{j}')
    for j in N_c:
        for k in Kset:
            check(x0[k, 0, n + 1] + z1[k, j], '<=', 1, f'c20a_{j}_{k}')
    for j in N_d:
        for k in Kset:
            check(x0[k, 0, n + 1] + z2[k, j], '<=', 1, f'c20b_{j}_{k}')
    for k in Kset:
        for i, j in A:
            if i in N_c_set and j in N_c_set:
                check(lmtz[k, j], '>=', lmtz[k, i] + 1 - (n + 1) * (1 - x0[k, i, j] - x1[k, i, j]), f'mtz_{k}_{i}_{j}')
    for k in range(K - 1):
        check(x0[k, 0, n + 1], '<=', x0[k + 1, 0, n + 1], f'sym_{k}')
    passed = failed_checks == 0
    checks = dict(passed=passed, complete_for_coded_model=True,
                  checked=dict(variables=len(bindings), **counts),
                  max_violation=max_violation, failed_check_count=failed_checks,
                  tolerance=tolerance, integer_tolerance=tolerance, failures=failures,
                  decision_source=source, objective_recomputed=objective)
    return dict(passed=passed, method="truck_drone_row_replay", checks=checks)
