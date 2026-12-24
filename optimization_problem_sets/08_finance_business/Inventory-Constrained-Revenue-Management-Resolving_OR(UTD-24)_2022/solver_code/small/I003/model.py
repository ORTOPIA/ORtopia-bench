import math

import numpy as np


_INSTANCE_SHA256 = "db2c4b2c8de57069f97774e300102310f8e7efde6d7328f59dcae0d3b0ee3498"


def _row_maxima(stock, ticks_per_unit, offset, min_action, max_action,
                intercept, slope, residual_means, continuations):
    """Maximize every Bellman row over a sliding interval of residual ticks.

    Let x be physical stock and z the physical stock after subtracting mean
    demand but before applying the shock or truncation. Write M(z) for mean
    end stock and C(z) for the continuation. The payoff times slope is
    (intercept-x+z)*(x-M(z)) + slope*C(z). Apart from a row-only
    term, this is affine in x with increasing slope z+M(z). The smallest
    maximizing column is therefore nondecreasing as sliding bounds move up.
    """
    top = stock.size - 1
    values = np.zeros(top + 1)
    actions = np.full(top + 1, min_action, dtype=np.int32)
    if top == 0:
        return values, actions
    row_left = np.array([1], dtype=np.int64)
    row_right = np.array([top], dtype=np.int64)
    col_left = np.array([1 - max_action], dtype=np.int64)
    col_right = np.array([top - min_action], dtype=np.int64)
    while row_left.size:
        rows = (row_left + row_right) // 2
        low = np.maximum(col_left, rows - max_action)
        high = np.minimum(col_right, rows - min_action)
        lengths = high - low + 1
        starts = np.cumsum(lengths) - lengths
        positions = np.arange(starts[-1] + lengths[-1], dtype=np.int64)
        groups = np.repeat(np.arange(rows.size), lengths)
        cols = low[groups] + positions - starts[groups]
        query_rows = rows[groups]
        mean_demand = (query_rows - cols) / ticks_per_unit + offset
        idx = cols + max_action
        scores = ((intercept - mean_demand) / slope
                  * (stock[query_rows] - residual_means[idx]) + continuations[idx])
        maxima = np.maximum.reduceat(scores, starts)
        first = np.minimum.reduceat(
            np.where(scores == maxima[groups], positions, positions.size), starts
        )
        winners = cols[first]
        values[rows] = maxima
        actions[rows] = rows - winners
        left = rows > row_left
        right = rows < row_right
        row_left = np.concatenate((row_left[left], rows[right] + 1))
        row_right = np.concatenate((rows[left] - 1, row_right[right]))
        col_left = np.concatenate((col_left[left], winners[right]))
        col_right = np.concatenate((winners[left], col_right[right]))
    return values, actions


def _grid_bounds(data, scale):
    """Use a binary-exact tiny offset so that endpoint tests are unambiguous."""
    intercept, slope = data["intercept"], data["slope"]
    low_price, high_price = data["continuous_price_interval"]
    offset = 2.0 ** -44
    min_action = math.ceil((intercept - slope * high_price - offset) * scale)
    max_action = math.floor((intercept - slope * low_price - offset) * scale)
    return offset, min_action, max_action


def _grid_dp(data, scale, remaining):
    horizon = data["horizon"]
    intercept, slope = data["intercept"], data["slope"]
    tail = data["shock_tail"]
    initial_tick = round(scale * data["inventory"])
    offset, min_action, max_action = _grid_bounds(data, scale)
    if max_action < min_action:
        return None
    shock_weights = ((-1, tail), (0, 1.0 - 2.0 * tail), (1, tail))
    ticks = np.arange(initial_tick + 1, dtype=np.int32)
    residual = np.arange(-max_action, initial_tick - min_action + 1, dtype=np.int32)
    next_ticks = [np.maximum(0, residual - shock * scale) for shock, _ in shock_weights]
    continuation = np.zeros(ticks.size)
    rows = []
    for elapsed in range(horizon - 1, -1, -1):
        if remaining() < 0.10:
            return None
        stock = np.maximum(0.0, ticks / scale - elapsed * offset)
        mean_stock = np.zeros(residual.size)
        expected_value = np.zeros(residual.size)
        for (_, weight), successor in zip(shock_weights, next_ticks):
            mean_stock += weight * np.maximum(0.0, successor / scale - (elapsed + 1) * offset)
            expected_value += weight * continuation[successor]
        continuation, actions = _row_maxima(
            stock, scale, offset, min_action, max_action, intercept, slope,
            mean_stock, expected_value,
        )
        rows.append(actions)
    return offset, rows[::-1]


def _interpolate_ticks(start, stop, first, last, ticks):
    span = stop - start
    return (first * span + (last - first) * (ticks - start) + span // 2) // span


def _pack_policy(data, scale, offset, rows):
    """Compress each action table to interpolated knots within one demand tick."""
    max_tick = len(rows[0]) - 1
    grid = np.arange(max_tick + 1, dtype=np.int64)
    policy_rows = []
    for actions in rows:
        knots = [[0, int(actions[0])]]
        stack = [(0, max_tick)] if max_tick else []
        while stack:
            left, right = stack.pop()
            if right - left > 1:
                proposed = _interpolate_ticks(
                    left, right, int(actions[left]), int(actions[right]), grid[left:right+1]
                )
                error = np.abs(proposed - actions[left:right+1])
                worst = int(error.argmax())
                if error[worst] > 1:
                    pivot = left + worst
                    stack.extend(((pivot, right), (left, pivot)))
                    continue
            knots.append([right, int(actions[right])])
        policy_rows.append(knots)
    return {
        "policy_type": "inventory_feedback_lattice",
        "ticks_per_unit": scale,
        "demand_offset": offset,
        "default_price": float(data["continuous_price_interval"][1]),
        "initial_inventory_tick": round(data["inventory"] * scale),
        "demand_tick_knots_by_period": policy_rows,
        "policy_definition": (
            "At forward period t with stock y>0, let k be "
            "floor(ticks_per_unit*(y+(t-1)*demand_offset)+0.5); for y=0 set k=0. "
            "Use row t-1 of demand_tick_knots_by_period. At a knot [k,j], "
            "use demand tick j. Between knots [l,jl] and [r,jr], set "
            "j=floor((jl*(r-k)+jr*(k-l))/(r-l)+0.5). Outside the tabulated tick "
            "range quote default_price; otherwise quote "
            "(intercept-(j/ticks_per_unit+demand_offset))/slope. "
            "From the initial state, shock e sends tick k to max(0,k-j-e*ticks_per_unit)."
        ),
    }


def _decode_row(max_tick, knots):
    demand_ticks = np.empty(max_tick + 1, dtype=np.int64)
    demand_ticks[0] = knots[0][1]
    for (left, first), (right, last) in zip(knots, knots[1:]):
        demand_ticks[left+1:right+1] = _interpolate_ticks(
            left, right, first, last, np.arange(left + 1, right + 1, dtype=np.int64)
        )
    return demand_ticks


def _replay(data, policy):
    """Forward probability propagation and actual sales accounting."""
    horizon = data["horizon"]
    if policy["policy_type"] == "constant_price":
        high_price = policy["price"]
        mean = data["intercept"] - data["slope"] * high_price
        tail = data["shock_tail"]
        total = data["inventory"]
        current = {0: 1.0}
        for _ in range(horizon):
            next_mass = {}
            for shock_sum, prob in current.items():
                for shock, weight in ((-1, tail), (0, 1.0 - 2.0 * tail), (1, tail)):
                    child = shock_sum + shock
                    next_mass[child] = next_mass.get(child, 0.0) + prob * weight
            current = next_mass
        return high_price * math.fsum(prob * min(total, horizon * mean + shock_sum)
                                     for shock_sum, prob in current.items())
    scale = policy["ticks_per_unit"]
    offset = policy["demand_offset"]
    intercept, slope = data["intercept"], data["slope"]
    tail = data["shock_tail"]
    shock_weights = ((-1, tail), (0, 1.0 - 2.0 * tail), (1, tail))
    initial_tick = policy["initial_inventory_tick"]
    ticks = np.arange(initial_tick + 1, dtype=np.int64)
    current = np.zeros(initial_tick + 1)
    current[initial_tick] = 1.0
    period_revenues = []
    for elapsed, knots in enumerate(policy["demand_tick_knots_by_period"]):
        demand_ticks = _decode_row(initial_tick, knots)
        stock = np.maximum(0., ticks / scale - elapsed * offset)
        mean = demand_ticks / scale + offset
        prices = (intercept - mean) / slope
        next_mass = np.zeros_like(current)
        realized_revenue = np.zeros_like(current)
        for shock, weight in shock_weights:
            child = np.maximum(0, ticks - demand_ticks - shock * scale)
            realized_revenue += weight * prices * np.minimum(stock, mean + shock)
            next_mass += np.bincount(child, weights=weight * current, minlength=ticks.size)
        period_revenues.append(float(np.sum(current * realized_revenue)))
        current = next_mass
    return math.fsum(period_revenues)


def solution_value(data, answer):
    return _replay(data, answer["decisions"]["variables"])


def solve_algorithm(data, remaining):
    policy = {"policy_type": "constant_price", "price": data["continuous_price_interval"][1]}
    value = _replay(data, policy)
    duration = 0.0
    for scale in (4, 32, 128, 512, 2048, 4096):
        started_with = remaining()
        if started_with < max(0.12, 6.0 * duration):
            break
        candidate = _grid_dp(data, scale, remaining)
        if candidate is None:
            break
        offset, rows = candidate
        proposed = _pack_policy(data, scale, offset, rows)
        proposed_value = _replay(data, proposed)
        if proposed_value > value:
            policy, value = proposed, proposed_value
        duration = max(0.0, started_with - remaining())
    return {
        "schema_version": "benchmark.template.v1",
        "problem_id": "P0515",
        "instance_sha256": _INSTANCE_SHA256,
        "decisions": {
            "instance_id": data["case"],
            "objective_value": value,
            "reference_evaluation": {
                "type": "point",
                "value": value,
                "method": "forward propagation with the supplied three-point demand shocks",
            },
            "variables": policy,
        },
    }
