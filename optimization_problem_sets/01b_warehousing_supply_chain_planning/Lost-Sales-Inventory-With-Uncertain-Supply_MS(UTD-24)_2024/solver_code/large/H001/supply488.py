"""Finite-grid adaptive lost-sales ordering, with observed deliveries and a real lead time."""
from dataclasses import dataclass

import numpy as np
from scipy import sparse

from core import csc_model




def structure(d, a):
    cap = a['capacities']
    return dict(positive_lead=d['lead'] >= 2, adaptive_horizon=d['periods'] > 2 * d['lead'] + 1,
                capacity_can_bind=bool(0 < cap[0] < cap[1] == d['maximum_order']),
                demand_can_be_censored=bool(a['demands'][0] == 0 < a['demands'][1]),
                simultaneous_costs=bool(np.all(a['costs'] > 0)))


@dataclass
class Stage:
    t: int
    before_stocks: int
    before_pipes: int
    stocks: int
    pipes: int
    before_row: int
    order_row: int
    before_col: int
    order_col: int


def layout(d):
    """Active pipeline digits are the trailing digits of a base-(M+1) integer."""
    lead, maximum = d['lead'], d['maximum_order']
    base = maximum + 1
    rows = cols = 0
    stages = []
    for t in range(1, d['periods'] - lead + 1):
        before_stocks = 1 + maximum * max(0, t - lead - 1)
        before_pipes = base ** min(t - 1, lead)
        stocks = 1 + maximum * max(0, t - lead)
        pipes = base ** min(t - 1, lead - 1)
        before_count = before_stocks * before_pipes if t > 1 else 0
        stage = Stage(t, before_stocks, before_pipes, stocks, pipes,
                      rows, rows + before_count, cols, cols + before_count)
        stages.append(stage)
        rows += before_count + stocks * pipes
        cols += before_count + stocks * pipes * base
    return stages, rows, cols


def one_period_twice(stock, a):
    holding, shortage = map(int, a['costs'])
    return sum(holding * np.maximum(stock - int(demand), 0) +
               shortage * np.maximum(int(demand) - stock, 0) for demand in a['demands'])


def terminal_table(d, a):
    """Exact current-plus-tail numerator in units of 1/(2*4**lead).

    No order placed after period T-L can arrive by T. Integrate those final
    L periods conditional on the actual inventory and every outstanding order.
    """
    lead, maximum = d['lead'], d['maximum_order']
    base = maximum + 1
    max_stock = maximum * (d['periods'] - lead)
    previous = one_period_twice(np.arange(max_stock + 1, dtype='i8'), a)[:, None]
    for k in range(1, lead + 1):
        stock = np.arange(max_stock - k * maximum + 1, dtype='i8')
        width = base ** (k - 1)
        current = np.empty((len(stock), base, width), dtype='i8')
        for next_order in range(base):
            value = current[:, next_order, :]
            value[:] = (one_period_twice(stock, a) * 4 ** k)[:, None]
            for demand in a['demands']:
                inventory = np.maximum(stock - int(demand), 0)
                for capacity in a['capacities']:
                    value += previous[inventory + min(next_order, int(capacity))]
        previous = current.reshape(len(stock), -1)
    return previous


def matrix(d, a):
    stages, nrow, ncol = layout(d)
    base = d['maximum_order'] + 1
    row, col, val = [], [], []
    cost = np.zeros(ncol)

    def put(rr, cc, weight):
        row.append(np.asarray(rr, dtype='i4'))
        col.append(np.asarray(cc, dtype='i4'))
        val.append(np.full(len(rr), weight))

    for k, s in enumerate(stages):
        if k:
            local = np.arange(s.before_stocks * s.before_pipes, dtype='i4')
            inventory, pipe = np.divmod(local, s.before_pipes)
            matured, remaining = np.divmod(pipe, s.pipes)
            zcol = s.before_col + local
            put(s.before_row + local, zcol, 1.)
            for capacity in a['capacities']:
                available = inventory + np.minimum(matured, capacity)
                put(s.order_row + available * s.pipes + remaining, zcol, -.5)
        local = np.arange(s.stocks * s.pipes * base, dtype='i4')
        stock, pipe_with_order = np.divmod(local, s.pipes * base)
        xcol = s.order_col + local
        put(s.order_row + local // base, xcol, 1.)
        if k + 1 < len(stages):
            nxt = stages[k + 1]
            for demand in a['demands']:
                inventory = np.maximum(stock - demand, 0)
                put(nxt.before_row + inventory * nxt.before_pipes + pipe_with_order, xcol, -.5)
            cost[xcol] = one_period_twice(stock, a) / 2
        else:
            cost[xcol] = terminal_table(d, a).ravel() / (2 * 4 ** d['lead'])
    mat = sparse.coo_matrix((np.concatenate(val), (np.concatenate(row), np.concatenate(col))),
                            shape=(nrow, ncol)).tocsc()
    mat.sum_duplicates()
    rhs = np.zeros(nrow)
    rhs[0] = 1.
    return mat, cost, rhs


def build(env, d, a):
    mat, cost, rhs = matrix(d, a)
    model = csc_model(env, mat, cost, np.full(len(rhs), b'='), rhs, np.full(len(cost), b'C'))
    model.Params.Method = 1
    return model, None, lambda raw: dict(state_action_mass=raw)


def replay(d, a, raw):
    """Re-create transitions using reshaped mass tables, independent of CSC indexing."""
    stages, _, cols = layout(d)
    if len(raw) != cols or not np.all(np.isfinite(raw)):
        return dict(passed=False, objective=0.)
    base = d['maximum_order'] + 1
    arrivals = None
    cost = residual = 0.
    for k, s in enumerate(stages):
        if k == 0:
            available = np.ones((1, 1))
        else:
            before = raw[s.before_col:s.order_col].reshape(s.before_stocks, s.before_pipes)
            residual = max(residual, float(np.max(np.abs(before - arrivals))))
            before = before.reshape(s.before_stocks, -1, s.pipes)
            available = np.zeros((s.stocks, s.pipes))
            for matured in range(before.shape[1]):
                for cap in a['capacities']:
                    offset = min(matured, int(cap))
                    available[offset:offset+s.before_stocks] += .5 * before[:, matured]
        end = stages[k + 1].before_col if k + 1 < len(stages) else cols
        order = raw[s.order_col:end].reshape(s.stocks, s.pipes, base)
        residual = max(residual, float(np.max(np.abs(order.sum(axis=2) - available))),
                       float(abs(order.sum() - 1)))
        if k + 1 < len(stages):
            chosen = order.reshape(s.stocks, -1)
            arrivals = np.zeros_like(chosen)
            cost += float(one_period_twice(np.arange(s.stocks), a) @ chosen.sum(axis=1)) / 2
            for demand in a['demands']:
                unmet = min(s.stocks, int(demand) + 1)
                arrivals[0] += .5 * chosen[:unmet].sum(axis=0)
                if unmet < s.stocks:
                    arrivals[1:s.stocks-unmet+1] += .5 * chosen[unmet:]
        else:
            cost += float(terminal_table(d, a).ravel() @ order.ravel()) / (2 * 4 ** d['lead'])
    return dict(passed=bool(np.min(raw) >= -1e-7 and residual <= 2e-6),
                objective=cost, max_probability_residual=residual)


def verify(d, a, solution):
    return replay(d, a, np.asarray(solution['state_action_mass']))


def exact_certificate(d, a):
    """Integer Bellman lower bound, then a separate exact forward policy evaluation."""
    import hashlib
    stages, _, _ = layout(d)
    base = d['maximum_order'] + 1
    horizon = d['periods']
    denom = 2 * 4 ** (horizon - 1)
    max_cost = int(max(a['costs'])) * max(horizon * d['maximum_order'], int(max(a['demands'])))
    if denom * horizon * max_cost > np.iinfo('i8').max:
        raise ArithmeticError('Instance exceeds the exact signed integer range')
    policy = {}
    tail = terminal_table(d, a)
    next_best = None
    for s in reversed(stages):
        if next_best is None:
            actions = tail.reshape(s.stocks, s.pipes, base)
        else:
            nxt = stages[s.t]
            stock = np.arange(s.stocks, dtype='i8')
            actions = np.empty((s.stocks, nxt.before_pipes // nxt.pipes, nxt.pipes), dtype='i8')
            cost = (one_period_twice(stock, a) * 4 ** (horizon - s.t))[:, None]
            for matured in range(actions.shape[1]):
                vals = actions[:, matured]
                vals[:] = cost
                for demand in a['demands']:
                    remainder = np.maximum(stock - int(demand), 0)
                    for capacity in a['capacities']:
                        vals += next_best[remainder + min(matured, int(capacity))]
            actions = actions.reshape(s.stocks, s.pipes, base)
        policy[s.t] = np.argmin(actions, axis=2).astype('u1')
        next_best = actions.min(axis=2)
    lower = int(next_best[0, 0])
    mass = np.ones((1, 1), dtype='i8')
    upper = 0
    digest = hashlib.sha256()
    for s in stages:
        choices = policy[s.t]
        digest.update(choices.tobytes())
        if int(mass.sum()) != 4 ** (s.t - 1):
            raise ValueError('Forward propagation lost probability')
        if s.t == stages[-1].t:
            selected = np.take_along_axis(tail.reshape(s.stocks, s.pipes, base), choices[:,:,None], axis=2)
            upper += int((selected[:,:,0] * mass).sum())
            break
        upper += int(one_period_twice(np.arange(s.stocks), a) @ mass.sum(axis=1)) * 4 ** (horizon - s.t)
        orders = np.zeros((s.stocks, s.pipes, base), dtype='i8')
        np.put_along_axis(orders, choices[:,:,None], mass[:,:,None], axis=2)
        nxt = stages[s.t]
        unrolled = orders.reshape(s.stocks, nxt.before_pipes)
        before = np.zeros_like(unrolled)
        for demand in a['demands']:
            stop = min(s.stocks, int(demand) + 1)
            before[0] += unrolled[:stop].sum(axis=0)
            if stop < s.stocks:
                before[1:s.stocks-stop+1] += unrolled[stop:]
        before = before.reshape(nxt.before_stocks, -1, nxt.pipes)
        mass = np.zeros((nxt.stocks, nxt.pipes), dtype='i8')
        for matured in range(before.shape[1]):
            for cap in a['capacities']:
                receipt = min(matured, int(cap))
                mass[receipt:receipt+nxt.before_stocks] += before[:,matured]
    if upper != lower:
        raise ValueError('Independently propagated feasible policy failed the exact Bellman bound')
    return dict(lower_numerator=lower, upper_numerator=upper, denominator=denom,
                checked_order_choices=sum(s.stocks * s.pipes * base for s in stages),
                evaluated_policy_states=sum(s.stocks * s.pipes for s in stages),
                policy_sha256=digest.hexdigest(), carrier='signed integer dyadic numerators')


def verify_optimal(d, a):
    proof = exact_certificate(d, a)
    return proof['lower_numerator'] / proof['denominator']
