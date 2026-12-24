import numpy as np
import math
from decimal import Decimal as D, localcontext
from fractions import Fraction
F = Fraction

def number(value):
    return float(Fraction(str(value)))

def integral_at(points, grid, values, prefix):
    """Antiderivative of a piecewise-linear value function, zero at stock zero."""
    spacing = grid[1]
    positions = np.clip(points / spacing, 0.0, len(grid) - 1.0)
    indices = np.minimum(positions.astype(np.int64), len(grid) - 2)
    offsets = (positions - indices) * spacing
    slopes = (values[indices + 1] - values[indices]) / spacing
    return prefix[indices] + values[indices] * offsets + 0.5 * slopes * offsets ** 2

def expected_return(stock, mean, a, b, w, grid, values, prefix):
    """Integrate capped revenue and the interpolated continuation exactly."""
    mean = np.asarray(mean)
    low = mean * (1.0 - w)
    high = mean * (1.0 + w)
    width = high - low
    safe_width = np.maximum(width, 1e-100)
    lower_stock = np.maximum(stock - high, 0.0)
    upper_stock = np.maximum(stock - low, 0.0)
    continuation = (integral_at(upper_stock, grid, values, prefix) - integral_at(lower_stock, grid, values, prefix)) / safe_width
    expected_leftover = np.where(stock >= high, stock - mean, np.maximum(stock - low, 0.0) ** 2 / (2.0 * safe_width))
    sales = np.maximum(stock - expected_leftover, 0.0)
    result = (a - mean) / b * sales + continuation
    return np.where(mean <= 1e-14, np.interp(stock, grid, values), result)

def prefix_integrals(grid, values):
    prefix = np.empty_like(values)
    prefix[0] = 0.0
    prefix[1:] = np.cumsum((values[:-1] + values[1:]) * (0.5 * grid[1]))
    return prefix

def optimize_item(item, periods, grid_size=8193):
    a = number(item['fit']['intercept'])
    b = number(item['fit']['decrease'])
    w = number(item['width_to_mean'])
    stock = number(item['stock'])
    price_low, price_high = map(number, item['price_range'])
    grid = np.linspace(0.0, stock, grid_size)
    values = np.zeros(grid_size)
    price_rows = []
    mean_low = max(0.0, a - b * price_high)
    mean_high = max(mean_low, a - b * price_low)
    candidates = np.linspace(mean_low, mean_high, 65)
    golden = (np.sqrt(5.0) - 1.0) / 2.0
    for _ in range(periods):
        prefix = prefix_integrals(grid, values)

        def evaluate(mean):
            return expected_return(grid, mean, a, b, w, grid, values, prefix)
        best_value = np.full(grid_size, -np.inf)
        best_index = np.zeros(grid_size, dtype=np.int64)
        for index, candidate in enumerate(candidates):
            trial = evaluate(candidate)
            improved = trial > best_value
            best_value[improved] = trial[improved]
            best_index[improved] = index
        left = candidates[np.maximum(best_index - 1, 0)].copy()
        right = candidates[np.minimum(best_index + 1, len(candidates) - 1)].copy()
        x_left = right - golden * (right - left)
        x_right = left + golden * (right - left)
        f_left = evaluate(x_left)
        f_right = evaluate(x_right)
        for _ in range(48):
            move_right = f_left < f_right
            left = np.where(move_right, x_left, left)
            right = np.where(move_right, right, x_right)
            x_left = right - golden * (right - left)
            x_right = left + golden * (right - left)
            f_left = evaluate(x_left)
            f_right = evaluate(x_right)
        mean = np.where(f_left >= f_right, x_left, x_right)
        optimized = evaluate(mean)
        use_coarse = best_value > optimized
        mean = np.where(use_coarse, candidates[best_index], mean)
        values = np.maximum(best_value, optimized)
        prices = np.clip((a - mean) / b, price_low, price_high)
        prices[0] = price_high
        price_rows.append(prices)
    return (grid, price_rows, float(values[-1]))

def pricing(data):
    periods = int(data['periods'])
    policies = []
    for index, item in enumerate(data['items']):
        grid, rows, bellman_value = optimize_item(item, periods)
        policies.append({'item_index': index, 'brand': item['fit'].get('brand', str(index)), 'inventory_grid': grid.tolist(), 'prices_by_periods_remaining': {str(h): prices.tolist() for h, prices in enumerate(rows, 1)}})
    return policies

def compute_bounds(instance):
    with localcontext() as ctx:
        ctx.prec = 60
        z = pricing(instance)
        qD = lambda f: D(F(f).numerator) / D(F(f).denominator)
        profit = 0
        cnt = 0
        for item, dt in zip(instance['items'], z):
            assert dt['brand'] == item['fit']['brand']
            a, b = [D(str(item['fit'][k])) for k in ['intercept', 'decrease']]
            scale = qD(item['stock']) / 8192
            w = qD(item['width_to_mean'])
            Y = [D(0)] * 8193
            for j in range(1, 9):
                B = [D(0)]
                for v in Y:
                    B.append(B[-1] + v * scale)

                def integrate(s):
                    k = int(s / scale)
                    return B[k] + (s - k * scale) * Y[k]
                new = []
                for i, price in enumerate(dt['prices_by_periods_remaining'][str(j)]):
                    x = i * scale
                    assert abs(float(x) - dt['inventory_grid'][i]) < 1e-09
                    pr = D(str(price)).quantize(D('0.000000001'), rounding='ROUND_DOWN')
                    assert 0 <= pr <= a / b
                    rate = a - b * pr
                    hi = max(D(0), x - rate * (1 - w))
                    lo = max(D(0), x - rate * (1 + w))
                    assert rate > 1e-13
                    left = (hi ** 2 - lo ** 2) / (4 * w * rate)
                    value = pr * (x - left) + (integrate(hi) - integrate(lo)) / (2 * w * rate)
                    new.append(max(D(0), value - D('1e-16')))
                assert len(new) == 8193 and new[0] == 0
                Y = new
            profit += Y[-1]
        return {'lower_bound': profit}
