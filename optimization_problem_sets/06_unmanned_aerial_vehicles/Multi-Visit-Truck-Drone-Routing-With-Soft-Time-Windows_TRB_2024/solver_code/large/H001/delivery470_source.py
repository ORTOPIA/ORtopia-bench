# Original matrix builder from frozen 05_solver.py; no solver or warm start.
import gurobipy as gp
from gurobipy import GRB

def build_model(model, p):
    n, N, Nc, Ns, Ne, A, Nd = (p[t] for t in ('n', 'N', 'Nc', 'Ns', 'Ne', 'A', 'Nd'))
    eligible = p['eligible']
    K, Q = range(p['m']), range(p['S'])
    M, B, W, Wd = (p[t] for t in ('M', 'B', 'W', 'Wd'))
    service, drone_service = p['service'], p['drone_service']
    launch, retrieval = p['launch'], p['retrieval']
    td, tt, r = p['drone_travel'], p['truck_travel'], p['truck_distance']
    # Gurobi treats bounds at its infinity sentinel as infinite. Fail clearly
    # rather than silently replacing a finite source domain with an unbounded one.
    if B >= GRB.INFINITY or Wd >= GRB.INFINITY or n >= GRB.INFINITY:
        raise ValueError('A finite variable upper bound reaches Gurobi infinity; exact encoding is unavailable')

    blocks = {}

    def variables(name, *indices, vtype=GRB.CONTINUOUS, lb=0.0, ub=GRB.INFINITY):
        block = model.addVars(*indices, vtype=vtype, lb=lb, ub=ub, name=name)
        blocks[name] = block
        return block

    x = variables('x', A, K, vtype=GRB.BINARY, ub=1)
    y = variables('y', A, K, vtype=GRB.BINARY, ub=1)
    h = variables('hat_y', A, K, vtype=GRB.BINARY, ub=1)
    z = variables('z', Nc, K, vtype=GRB.BINARY, ub=1)
    u = variables('u', K, vtype=GRB.BINARY, ub=1)
    energy = variables('e', Ns, K, ub=B)
    payload = variables('w', Ns, K, ub=Wd)
    variables('lambda', Nc, K, vtype=GRB.INTEGER, lb=1, ub=n)
    omega = variables('omega', Ns, K, Q)
    dm = variables('delta_minus', Nc, Q)
    dp = variables('delta_plus', Nc, Q)
    delta = variables('delta', K, Q)
    tau = variables('tau', Ne, K, Q)
    htau = variables('hat_tau', Ne, K, Q)
    phi = variables('phi', Ns, Q)
    bar = variables('bar_tau', Ns, K, Q)
    alpha = variables('alpha', Nc, Q, vtype=GRB.BINARY, ub=1)
    beta = variables('beta', Nc, Q, vtype=GRB.BINARY, ub=1)
    gamma = variables('gamma', Nc, K, Q, vtype=GRB.BINARY, ub=1)

    pred, succ = {i: [] for i in N}, {i: [] for i in N}
    for i, j in A:
        succ[i].append(j)
        pred[j].append(i)
    incoming_x, incoming_y, incoming_h = {}, {}, {}
    outgoing_x, outgoing_y, outgoing_h = {}, {}, {}
    incoming_hd, outgoing_hd = {}, {}
    for k in K:
        for i in N:
            incoming_x[i, k] = gp.quicksum(x[j, i, k] for j in pred[i])
            incoming_y[i, k] = gp.quicksum(y[j, i, k] for j in pred[i])
            incoming_h[i, k] = gp.quicksum(h[j, i, k] for j in pred[i])
            outgoing_x[i, k] = gp.quicksum(x[i, j, k] for j in succ[i])
            outgoing_y[i, k] = gp.quicksum(y[i, j, k] for j in succ[i])
            outgoing_h[i, k] = gp.quicksum(h[i, j, k] for j in succ[i])
            incoming_hd[i, k] = gp.quicksum(h[j, i, k] for j in pred[i] if j in eligible)
            outgoing_hd[i, k] = gp.quicksum(h[i, j, k] for j in succ[i] if j in eligible)

    def cname(label, *indices):
        return label + '[' + ','.join(str(i) for i in indices) + ']'

    def add(row, label, *indices):
        model.addConstr(row, name=cname(label, *indices))

    def band(target, center, radius, label, *indices):
        add(target >= center - radius, label + '_lower', *indices)
        add(target <= center + radius, label + '_upper', *indices)

    objective = (
        p['c'] * gp.quicksum(r[i, j] * (x[i, j, k] + y[i, j, k]) for k in K for i, j in A)
        + p['chat'] * (
            gp.quicksum(td[i, j] * h[i, j, k] for k in K for i, j in A)
            + gp.quicksum(drone_service[i] * z[i, k] for k in K for i in Nd)
        )
        + p['c0'] * gp.quicksum(u[k] for k in K)
        + p['scenario_weight'] * (
            gp.quicksum(p['ce'] * dm[i, q] + p['cl'] * dp[i, q] for q in Q for i in Nc)
            + gp.quicksum(p['ck'][k] * delta[k, q] for q in Q for k in K)
        )
    )
    model.setObjective(objective, GRB.MINIMIZE)

    # (2)-(8): a single shared first-stage routing/deployment block.
    for k in K:
        add(outgoing_x[0, k] + outgoing_y[0, k] == 1, '2a_departure', k)
        add(incoming_x[n + 1, k] + incoming_y[n + 1, k] == 1, '2a_return', k)
        add(outgoing_x[0, k] + outgoing_h[0, k] == 1, '2b_departure', k)
        add(incoming_x[n + 1, k] + incoming_h[n + 1, k] == 1, '2b_return', k)
        for i in Nc:
            add(incoming_x[i, k] + incoming_y[i, k] == outgoing_x[i, k] + outgoing_y[i, k],
                '3a', i, k)
            add(incoming_x[i, k] + incoming_h[i, k] == outgoing_x[i, k] + outgoing_h[i, k],
                '3b', i, k)
            add(outgoing_h[i, k] - z[i, k] <= outgoing_y[i, k], '6a', i, k)
            add(incoming_h[i, k] - z[i, k] <= incoming_y[i, k], '6b', i, k)
        for i in Nd:
            add(2 * z[i, k] <= incoming_h[i, k] + outgoing_h[i, k], '4', i, k)
        add(gp.quicksum(incoming_x[i, k] + incoming_y[i, k] for i in Nc)
            + gp.quicksum(z[i, k] for i in Nd) <= n * u[k], '8', k)
        add(gp.quicksum(p['demand'][i] * (incoming_x[i, k] + incoming_y[i, k]) for i in Nc)
            + gp.quicksum(p['demand'][i] * z[i, k] for i in Nd) <= W, '10', k)
    for i in Nc:
        truck_service = gp.quicksum(incoming_x[i, k] + incoming_y[i, k] for k in K)
        add(truck_service + gp.quicksum(z[i, k] for k in K) == 1, '5a', i)
        if i not in eligible:
            add(truck_service == 1, '5b', i)
        add(gp.quicksum(outgoing_h[i, k] for k in K) <= 1, '7a', i)
        add(gp.quicksum(incoming_h[i, k] for k in K) <= 1,
            '7b_source_supported_customer_arrival_scope', i)

    # (11)-(12): literal finite-M payload/endurance restrictions.
    for k in K:
        for i in Ns:
            add(energy[i, k] <= B * (2 - outgoing_y[i, k] - outgoing_hd[i, k]), '12a', i, k)
        for i, j in A:
            if j in eligible:
                radius = M * (2 - h[i, j, k] - z[j, k])
                band(payload[j, k], payload[i, k] - p['demand'][j], radius, '11a', i, j, k)
                band(energy[j, k], energy[i, k] + td[i, j] + drone_service[j],
                     radius, '12b', i, j, k)
            if i in eligible:
                # Here (i,j) is the printed (j,i) in (11b).
                add(payload[i, k] <= M * (2 - incoming_y[j, k] - h[i, j, k]), '11b', i, j, k)
                add(energy[i, k] + td[i, j]
                    - M * (2 - h[i, j, k] - incoming_y[j, k]) <= B, '12c', i, j, k)

    # (14)-(20): one full block per identifier; duplicate scenarios stay distinct.
    for q in Q:
        for k in K:
            for i, j in A:
                if i in eligible:
                    band(htau[j, k, q], phi[i, q] + drone_service[i] + td[i, j],
                         M * (2 - h[i, j, k] - z[i, k]), '14', i, j, k, q)
                if j in eligible:
                    band(htau[j, k, q], bar[i, k, q] + retrieval + launch + td[i, j],
                         M * (3 - outgoing_y[i, k] - h[i, j, k] - incoming_hd[i, k]),
                         '15a', i, j, k, q)
                    band(htau[j, k, q], phi[i, q] + service[i] + launch + td[i, j],
                         M * (2 - outgoing_y[i, k] - h[i, j, k] + incoming_hd[i, k]),
                         '15b', i, j, k, q)
                truck_setup_wait_travel = launch * outgoing_hd[i, k] + omega[i, k, q] + tt[i, j, q]
                band(tau[j, k, q], bar[i, k, q] + retrieval + truck_setup_wait_travel,
                     M * (2 - x[i, j, k] - y[i, j, k] - incoming_hd[i, k]),
                     '16a', i, j, k, q)
                band(tau[j, k, q], phi[i, q] + service[i] + truck_setup_wait_travel,
                     M * (1 - x[i, j, k] - y[i, j, k] + incoming_hd[i, k]),
                     '16b', i, j, k, q)
            for i in Nd:
                band(phi[i, q], htau[i, k, q], M * (1 - z[i, k]), '17a', i, k, q)
            for i in Nc:
                band(phi[i, q], tau[i, k, q], M * (1 - incoming_x[i, k] - incoming_y[i, k]),
                     '17b', i, k, q)
                add(htau[i, k, q] - tau[i, k, q] - service[i] <= M * (1 - gamma[i, k, q]),
                    '20a', i, k, q)
                add(bar[i, k, q] >= htau[i, k, q], '20b_lower', i, k, q)
                add(bar[i, k, q] <= htau[i, k, q] + M * gamma[i, k, q], '20b_upper', i, k, q)
                add(bar[i, k, q] >= tau[i, k, q] + service[i], '20c_lower', i, k, q)
                add(bar[i, k, q] <= tau[i, k, q] + service[i] + M * (1 - gamma[i, k, q]),
                    '20c_upper', i, k, q)
            add(delta[k, q] >= htau[n + 1, k, q] - p['depot_end']
                - M * (1 - gp.quicksum(h[i, n + 1, k] for i in Nd)), '18a', k, q)
            add(delta[k, q] >= tau[n + 1, k, q] - p['depot_end']
                - M * (1 - gp.quicksum(x[i, n + 1, k] + y[i, n + 1, k] for i in Nc)),
                '18b', k, q)
        for i in Nc:
            e, l = p['lower'][i], p['upper'][i]
            add(phi[i, q] - e <= M * (1 - alpha[i, q]), '19a', i, q)
            add(dm[i, q] <= M * alpha[i, q], '19b', i, q)
            add(dm[i, q] >= e - phi[i, q], '19c_lower', i, q)
            add(dm[i, q] <= e - phi[i, q] + M * (1 - alpha[i, q]), '19c_upper', i, q)
            add(l - phi[i, q] <= M * (1 - beta[i, q]), '19d', i, q)
            add(dp[i, q] <= M * beta[i, q], '19e', i, q)
            add(dp[i, q] >= phi[i, q] - l, '19f_lower', i, q)
            add(dp[i, q] <= phi[i, q] - l + M * (1 - beta[i, q]), '19f_upper', i, q)
            add(alpha[i, q] + beta[i, q] <= 1, '19g', i, q)

    model.update()
    actual = {
        'variables': int(model.NumVars), 'constraints': int(model.NumConstrs),
        'binary_variables': int(model.NumBinVars),
        'general_integer_variables': int(model.NumIntVars - model.NumBinVars),
        'continuous_variables': int(model.NumVars - model.NumIntVars),
    }
    for key, value in actual.items():
        if value != p['expected_counts'][key]:
            raise RuntimeError(f'Construction count mismatch for {key}: built {value}, '
                               f'expected {p["expected_counts"][key]}')
    return blocks, actual
