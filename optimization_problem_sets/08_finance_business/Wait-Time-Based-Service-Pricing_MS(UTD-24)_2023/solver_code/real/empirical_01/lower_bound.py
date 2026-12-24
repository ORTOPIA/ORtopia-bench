import math
import numpy as np
from decimal import Decimal as D, localcontext
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve

def improve_policy(workloads, bias, spacing, demand, waiting_ratio):
    """Optimize the arrival action in the continuous-time Bellman equation."""
    lower = np.sqrt(2.0 * waiting_ratio * workloads)
    feasible = lower <= 1.0
    left = np.minimum(lower, 1.0)
    right = np.ones_like(left)

    def advantage(duration):
        future = np.interp(workloads + duration, workloads, bias)
        return duration * (1.0 - duration) + future - bias
    ratio = (math.sqrt(5.0) - 1.0) / 2.0
    first = right - ratio * (right - left)
    second = left + ratio * (right - left)
    first_value = advantage(first)
    second_value = advantage(second)
    for _ in range(43):
        move_left = first_value < second_value
        left = np.where(move_left, first, left)
        right = np.where(move_left, right, second)
        first = right - ratio * (right - left)
        second = left + ratio * (right - left)
        first_value = advantage(first)
        second_value = advantage(second)
    duration = (left + right) / 2.0
    value = advantage(duration)
    for candidate in (np.minimum(lower, 1.0), np.ones_like(lower)):
        candidate_value = advantage(candidate)
        replace = candidate_value > value
        duration = np.where(replace, candidate, duration)
        value = np.where(replace, candidate_value, value)
    accepted = feasible & (value > 1e-12)
    return (np.where(accepted, duration, 0.0), np.where(accepted, value, 0.0))

def evaluate_grid_policy(workloads, duration, spacing, demand):
    """Solve the upwind generator's average-reward Poisson equations."""
    count = len(workloads)
    index = np.arange(count)
    landing = np.minimum((workloads + duration) / spacing, count - 1)
    low = np.floor(landing).astype(int)
    fraction = landing - low
    high = np.minimum(low + 1, count - 1)
    drift = np.full(count, 1.0 / spacing)
    drift[0] = 0.0
    rows = np.concatenate((index, index[1:], index, index))
    columns = np.concatenate((index, index[:-1], low, high))
    values = np.concatenate((drift + demand, -drift[1:], -demand * (1.0 - fraction), -demand * fraction))
    keep = columns != 0
    rows = np.concatenate((rows[keep], index))
    columns = np.concatenate((columns[keep], np.zeros(count, dtype=int)))
    values = np.concatenate((values[keep], np.ones(count)))
    matrix = coo_matrix((values, (rows, columns)), shape=(count, count)).tocsc()
    reward = demand * duration * (1.0 - duration)
    solution = spsolve(matrix, reward)
    bias = solution.copy()
    bias[0] = 0.0
    return (float(solution[0]), bias)

def optimize(demand, waiting_ratio, count, initial=None):
    upper = 1.0 + 1.0 / (2.0 * waiting_ratio)
    workloads = np.linspace(0.0, upper, count + 1)
    spacing = upper / count
    if initial is None:
        lower = np.sqrt(2.0 * waiting_ratio * workloads)
        duration = np.where(lower <= 1.0, np.maximum(0.5, lower), 0.0)
    else:
        previous_grid, previous_bias = initial
        bias = np.interp(workloads, previous_grid, previous_bias)
        duration, _ = improve_policy(workloads, bias, spacing, demand, waiting_ratio)
    last_gain = -1.0
    for iteration in range(40):
        gain, bias = evaluate_grid_policy(workloads, duration, spacing, demand)
        updated, values = improve_policy(workloads, bias, spacing, demand, waiting_ratio)
        old_values = duration * (1.0 - duration) + np.interp(workloads + duration, workloads, bias) - bias
        residual = float(np.max(values - old_values))
        duration = updated
        if residual < 2e-10 and abs(gain - last_gain) < 1e-09:
            break
        last_gain = gain
    return (workloads, duration, bias, gain)

def pricing(instance):
    cap = float(instance['max_paid_hours'])
    slope = float(instance['utility_slope_at_zero'])
    cost = float(instance['median_effective_USD_per_hour'])
    demand = float(instance['Lambda']) * cap
    waiting_ratio = cost / slope
    if min(cap, slope, cost) <= 0.0 or demand < 0.0:
        raise ValueError('The calibrated model requires positive cap, utility and waiting rate.')
    initial = None
    for count in (600, 1200, 2400, 4800, 9600, 19200, 38400, 76800, 153600, 307200):
        workloads, durations, bias, grid_gain = optimize(demand, waiting_ratio, count, initial)
        initial = (workloads, bias)
    cap = float(instance['max_paid_hours'])
    slope = float(instance['utility_slope_at_zero'])
    prices = slope * (1.0 - durations)
    accepted = durations > 0.0
    prices[accepted] *= 1.0 - 2e-12
    positive_indices = np.flatnonzero(accepted[1:])
    used_bands = int(positive_indices[-1] + 1) if len(positive_indices) else 0
    return {'price_at_zero': float(prices[0]), 'workload_upper_bounds': (cap * workloads[1:used_bands + 1]).tolist(), 'prices': prices[1:used_bands + 1].tolist()}

def compute_bounds(instance):
    with localcontext() as ctx:
        ctx.prec = 60
        z = pricing(instance)
        a, v0, C0, w = [D(str(instance[k])) for k in ('Lambda', 'utility_slope_at_zero', 'max_paid_hours', 'median_effective_USD_per_hour')]
        tmax = D(str(z['workload_upper_bounds'][-1]))
        times = [D(0)] + list(map(lambda x: D(str(x)), z['workload_upper_bounds']))

        def from_price(p):
            return C0 * (v0 - p) / v0
        idle = (-a * tmax).exp()
        avg = idle * from_price(D(str(z['price_at_zero'])))
        tot = avg * D(str(z['price_at_zero']))
        for i, v0raw in enumerate(z['prices']):
            left, right = (times[i], times[i + 1])
            price = D(str(v0raw)) - D('1e-10')
            duration = from_price(price)
            assert duration > tmax and 0 < price < v0 and (duration ** 2 * v0 >= 2 * w * C0 * right)
            weight = (a * (right - tmax)).exp() - (a * (left - tmax)).exp()
            avg += weight * duration
            tot += weight * duration * price
        g0 = tot / (avg + idle / a)
        return {'lower_bound': g0}
