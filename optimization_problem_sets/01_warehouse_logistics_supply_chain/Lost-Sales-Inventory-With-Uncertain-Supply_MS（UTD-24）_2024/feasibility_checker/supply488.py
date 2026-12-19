"""P0488 registered large-instance feasibility checks."""

from dataclasses import dataclass
import numpy as np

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
