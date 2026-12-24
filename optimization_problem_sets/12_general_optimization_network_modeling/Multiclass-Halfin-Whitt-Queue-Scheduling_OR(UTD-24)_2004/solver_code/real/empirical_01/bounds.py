import math
import numpy as np
from scipy import sparse
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import spsolve
from fractions import Fraction
F = Fraction

def numeric_vector(data, key):
    return np.array([float(Fraction(str(v))) for v in data[key]], dtype=float)

def discounted_policy_iteration(rates, costs, neighbors, alpha, terminal=None, initial=None):
    """Solve a finite discounted CTMDP with monotone jump rates.

    rates[action, state, direction] has outgoing rates. Missing neighbors
    are absorbing exit states when terminal is supplied, and reflected
    transitions otherwise. terminal gives the specified value on each exit.
    """
    action_count, state_count, _ = rates.shape
    rows = np.arange(state_count)
    valid = neighbors >= 0
    if terminal is None:
        active_rates = rates * valid[None, :, :]
        exit_cost = np.zeros((action_count, state_count))
    else:
        active_rates = rates
        exit_cost = np.sum(rates * (~valid)[None, :, :] * terminal, axis=2)
    total = active_rates.sum(axis=2)
    policy = np.argmin(costs, axis=0) if initial is None else initial.copy()
    value = np.zeros(state_count)
    for iteration in range(80):
        selected = active_rates[policy, rows]
        matrix_rows = [rows]
        matrix_cols = [rows]
        entries = [alpha + total[policy, rows]]
        for d in range(neighbors.shape[1]):
            mask = valid[:, d]
            matrix_rows.append(rows[mask])
            matrix_cols.append(neighbors[mask, d])
            entries.append(-selected[mask, d])
        matrix = sparse.coo_matrix((np.concatenate(entries), (np.concatenate(matrix_rows), np.concatenate(matrix_cols))), shape=(state_count, state_count)).tocsc()
        value = spsolve(matrix, costs[policy, rows] + exit_cost[policy, rows])
        neighbor_values = value[np.maximum(neighbors, 0)] * valid
        scores = costs + exit_cost + np.sum(active_rates * neighbor_values[None, :, :], axis=2) - total * value[None, :]
        best = np.min(scores, axis=0)
        new_policy = np.argmin(scores, axis=0)
        improve = scores[policy, rows] > best + 1e-10
        residual = float(np.max(np.abs(alpha * value - best)))
        if not np.any(improve):
            return (value, policy)
        policy[improve] = new_policy[improve]
    raise RuntimeError('Policy iteration did not converge')

def lattice_neighbors(shape):
    ids = np.arange(math.prod(shape)).reshape(shape)
    columns = []
    for axis in range(len(shape)):
        for direction in (1, -1):
            target = np.full(shape, -1, dtype=np.int64)
            source_slice = [slice(None)] * len(shape)
            target_slice = [slice(None)] * len(shape)
            if direction == 1:
                source_slice[axis] = slice(1, None)
                target_slice[axis] = slice(None, -1)
            else:
                source_slice[axis] = slice(None, -1)
                target_slice[axis] = slice(1, None)
            target[tuple(target_slice)] = ids[tuple(source_slice)]
            columns.append(target.ravel())
    return np.stack(columns, axis=1)

def physical_model(lam, mu, gamma, c, alpha, servers, initial):
    cap = max(64, int(max(initial)) + 30)
    shape = (cap + 1, cap + 1)
    q = np.stack(np.meshgrid(np.arange(cap + 1), np.arange(cap + 1), indexing='ij'), axis=-1).reshape(-1, 2)
    count = len(q)
    capacity = np.minimum(servers, q.sum(axis=1))
    min_a1 = np.maximum(0, capacity - q[:, 1])
    max_a1 = np.minimum(q[:, 0], capacity)
    action_count = servers + 1
    rates = np.zeros((action_count, count, 4))
    costs = np.empty((action_count, count))
    allocations = np.empty((action_count, count, 2), dtype=np.int64)
    for action in range(action_count):
        a1 = np.minimum(min_a1 + action, max_a1)
        allocation = np.column_stack((a1, capacity - a1))
        allocations[action] = allocation
        waiting = q - allocation
        deaths = allocation * mu + waiting * gamma
        rates[action, :, 0] = lam[0]
        rates[action, :, 1] = deaths[:, 0]
        rates[action, :, 2] = lam[1]
        rates[action, :, 3] = deaths[:, 1]
        costs[action] = waiting @ c
    neighbors = lattice_neighbors(shape)
    beta = c / (alpha + gamma)
    constant = float(lam @ beta / alpha)
    terminal = np.zeros_like(rates)
    for direction in range(4):
        next_q = q.copy()
        next_q[:, direction // 2] += 1 if direction % 2 == 0 else -1
        terminal[:, :, direction] = (constant + next_q @ beta)[None, :]
    _, policy = discounted_policy_iteration(rates, costs, neighbors, alpha, terminal=terminal)
    rows = np.arange(count)
    selected_a1 = allocations[policy, rows, 0].reshape(shape)
    return selected_a1.tolist()

def initial_policy(data):
    lam = numeric_vector(data, 'arrival_rates')
    mu = numeric_vector(data, 'service_rates')
    gamma = numeric_vector(data, 'abandonment_rates')
    c = numeric_vector(data, 'holding_costs') + numeric_vector(data, 'abandonment_penalty') * gamma
    alpha = float(Fraction(str(data['discount_per_minute'])))
    servers = int(data['number_of_servers'])
    return physical_model(lam, mu, gamma, c, alpha, servers, data['initial_population'])

def compute_bounds(instance):
    cfg = instance
    H = 50
    scale = 10 ** 11
    z = initial_policy(cfg)
    qstates = [(i, k - i) for k in range(0, H + 1) for i in range(k + 1)]
    idx = {t: k for k, t in enumerate(qstates)}
    mu, lam, g = [list(map(F, cfg[x])) for x in ('service_rates', 'arrival_rates', 'abandonment_rates')]
    a = F(cfg['discount_per_minute'])
    n = cfg['number_of_servers']
    c = [1 + v for v in g]

    def env(x, y):
        return sum((float(c[j] * ((x, y)[j] + lam[j] / a) / (a + min(mu[j], g[j]))) for j in range(2)))

    def rowsbuild(i, x, y, first):
        f, s = (first, min(x + y, n) - first)
        assert 0 <= f <= x and 0 <= s <= y
        cost = float(c[0] * (x - f) + c[1] * (y - s))
        links = {}
        margin = 0
        diag = float(a)
        for q0, v in [((x + 1, y), lam[0]), ((x, y + 1), lam[1]), ((x - 1, y), mu[0] * f + g[0] * (x - f)), ((x, y - 1), mu[1] * s + g[1] * (y - s))]:
            if v == 0:
                continue
            diag += float(v)
            if q0 in idx:
                links[idx[q0]] = -float(v)
            else:
                margin += float(v) * (env(*q0) + 1 / scale)
        links[i] = diag
        return (cost, margin, links)
    terms = [{j: rowsbuild(i, x, y, j) for j in range(max(0, min(n, x + y) - y), min(n, x) + 1)} for i, (x, y) in enumerate(qstates)]

    def policy(upper):
        A = [z[x][y] for x, y in qstates]
        for _ in range(28):
            B = []
            row = []
            col = []
            v = []
            for i, action in enumerate(A):
                rhs, margin, links = terms[i][action]
                B.append(rhs + upper * margin)
                for j, w0 in links.items():
                    row.append(i)
                    col.append(j)
                    v.append(w0)
            V = spsolve(csr_matrix((v, (row, col)), shape=(len(B), len(B))), np.array(B))

            def value(i, opt):
                a0, d0, t0 = terms[i][opt]
                return a0 + d0 * upper - sum((w1 * V[j] for j, w1 in t0.items()))
            upd = [min(terms[i], key=lambda j: value(i, j)) for i in range(len(B))]
            if min((value(i, j) for i, j in enumerate(upd))) > -1e-09:
                break
            A = upd
        return ([round(v0 * scale) + (200 if upper else -200) for v0 in V], A)
    u, act = policy(True)
    l, _ = policy(False)
    i = idx[tuple(cfg['initial_population'])]
    return {'lower_bound': l[i] / scale, 'upper_bound': u[i] / scale}
