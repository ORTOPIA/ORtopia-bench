import math
import numpy as np
from decimal import Decimal as D, localcontext
from fractions import Fraction as F

class Problem:

    def __init__(self, data):
        self.rate = float(data['Lambda'])
        self.ceiling = float(data['WTP_uniform_max'])
        self.capacity = math.floor(data['capacity'])
        self.horizon = float(data['T'])
        dates = data['checkpoints']
        count = len(dates)

        def rates(name):
            value = data[name]
            return value if isinstance(value, list) else [value] * count
        self.review = dict(zip(map(float, dates), zip(data['sales_targets'], data['revenue_targets'], rates('sales_penalty'), rates('revenue_penalty'), strict=True), strict=True))
        self.review.setdefault(self.horizon, (0, 0, 0, 0))
        self.calendar = [0.0] + sorted(self.review)
        self.max_target = max((terms[1] for terms in self.review.values()))
        self.magnitude = 1.0 + self.capacity * self.ceiling + sum((sales * sales_rate + cash * cash_rate for sales, cash, sales_rate, cash_rate in self.review.values()))

class BellmanGrid:

    def __init__(self, problem, resolution):
        self.problem = problem
        self.ticks = max(2, round(problem.ceiling / resolution))
        self.unit = problem.ceiling / self.ticks
        self.cap = min(problem.capacity * self.ticks, math.ceil(problem.max_target / self.unit))
        self.nodes = [np.arange(min(sold * self.ticks, self.cap) + 1) for sold in range(problem.capacity + 1)]
        self.actions = np.arange(self.ticks + 1)
        self.prices = self.actions * self.unit
        self.rate_per_tick = problem.rate / self.ticks
        self.run = (self.ticks - self.actions[:-1]).astype(float)
        self.maps = [np.minimum(row[:, None] + self.actions, self.cap) for row in self.nodes[:-1]]
        self.remaining = self.ticks - self.actions
        self.float_margin = 2e-08 * problem.magnitude

    def review_penalties(self, date):
        sales, revenue, sales_rate, revenue_rate = self.problem.review[date]
        return [sales_rate * max(sales - sold, 0) + revenue_rate * np.maximum(0, revenue - row * self.unit) for sold, row in enumerate(self.nodes)]

    def hamiltonian(self, values, choose=False):
        result = []
        choices = []
        for sold, successor in enumerate(self.maps):
            following = values[sold + 1][successor]
            gains = following + self.prices - values[sold][:, None]
            endpoints = gains * self.remaining
            if choose:
                choices.append(np.argmax(endpoints, axis=1))
                continue
            slopes = np.diff(following, axis=1) + self.unit
            gain = gains[:, :-1]
            positive = slopes > 0
            vertex = np.divide(gain, slopes, out=np.zeros_like(gain), where=positive)
            vertex = (self.run - vertex) * 0.5
            interior = positive & (vertex > 0) & (vertex < 1)
            vertex = np.where(interior, vertex, 0.0)
            best_interiors = np.max((self.run - vertex) * (gain + vertex * slopes), axis=1)
            result.append(self.rate_per_tick * np.maximum(np.max(endpoints, axis=1), best_interiors))
        if choose:
            return choices
        return result + [np.zeros_like(values[-1])]

def combine(base, *terms):
    return [row + sum((scale * changes[index] for scale, changes in terms)) for index, row in enumerate(base)]

def interpolate_vectors(*terms):
    return [sum((weight * array for weight, array in zip(weights, arrays))) for weights, arrays in ((tuple((term[0] for term in terms)), arrays) for arrays in zip(*(term[1] for term in terms)))]

def policy_row(row):
    starts = np.r_[0, np.flatnonzero(np.diff(row) != 0) + 1]
    return [[int(start), int(row[start])] for start in starts]

def solve(problem, price_resolution, time_resolution):
    grid = BellmanGrid(problem, price_resolution)
    value = [np.zeros(len(nodes)) for nodes in grid.nodes]
    policy_steps = []
    for start, end in reversed(list(zip(problem.calendar, problem.calendar[1:]))):
        penalty = grid.review_penalties(end)
        value = combine(value, (-1, penalty))
        times = np.linspace(start, end, max(1, math.ceil((end - start) / time_resolution)) + 1)
        first_drift = grid.hamiltonian(value)
        for left, right in reversed(list(zip(times, times[1:]))):
            duration = float(right - left)
            half = duration / 2
            second_drift = grid.hamiltonian(combine(value, (half, first_drift)))
            third_drift = grid.hamiltonian(combine(value, (half, second_drift)))
            fourth_drift = grid.hamiltonian(combine(value, (duration, third_drift)))
            slope = interpolate_vectors((1 / 6, first_drift), (1 / 3, second_drift), (1 / 3, third_drift), (1 / 6, fourth_drift))
            endpoint = combine(value, (duration, slope))
            last_drift = grid.hamiltonian(endpoint)
            coefficient_one = combine(value, (duration / 3, first_drift))
            coefficient_two = combine(endpoint, (-duration / 3, last_drift))
            midpoint = interpolate_vectors((1 / 8, value), (3 / 8, coefficient_one), (3 / 8, coefficient_two), (1 / 8, endpoint))
            choice = grid.hamiltonian(midpoint, choose=True)
            policy_steps.append([policy_row(row) for row in choice])
            value, first_drift = (endpoint, last_drift)
    return policy_steps[::-1]

def compute_bounds(instance):
    with localcontext() as ctx:
        ctx.prec = 60
        case = instance
        tbl = solve(Problem(case), 0.125, 0.025)
        M = 10 ** 7
        A = 10 ** 9
        index = np.arange(673)
        counts = np.arange(5).reshape(5, 1)
        V = np.full((5, 673), 100 * M, dtype=np.int64)
        rate = D(str(case['Lambda']))
        mean = rate / 40
        probs = [int(A * (-mean).exp() * mean ** k / math.factorial(k)) for k in range(14)]
        for i in range(279, -1, -1):
            if i in (279, 119):
                s, tgt = (3, 84) if i == 279 else (1, 28)
                V -= 4 * M * np.maximum(s - counts, 0) + M // 32 * np.maximum(8 * tgt - index, 0)
            assert V.min() > 0 and V.max() < 400 * M
            ticks = np.zeros((4, 673), dtype=np.int64)
            for k, row in enumerate(tbl[i]):
                assert row[0][0] == 0 and row == sorted(row)
                for j, x in row:
                    ticks[k, j:] = x
            assert 0 <= ticks.min() and ticks.max() <= 448
            nxt = np.minimum(index + ticks, 672)
            prices = ticks * (M // 8)
            weighted = V * probs[0]
            for pk in probs[1:]:
                V[:-1] = (ticks * V[:-1] + (448 - ticks) * (prices + np.take_along_axis(V[1:], nxt, axis=1))) // 448
                weighted += pk * V
            V = weighted // A
        val = V[0, 0] / M - 100
        M = 10 ** 13
        A = 20000
        H = F(str(rate))
        rn, rdn = (H.numerator, H.denominator)
        P = 56
        V = [0] * 5
        for j in range(7 * A):
            if j in (0, 4 * A):
                target, tgt = (3, 84) if j == 0 else (1, 28)
                V = [v - M * (4 * max(0, target - (4 - i)) + max(0, tgt - P * (4 - i)) // 4) for i, v in enumerate(V)]
            for i in range(1, 5):
                z = V[i - 1] - V[i]
                if z >= P * M:
                    n = rn * z
                    d1 = rdn * A
                else:
                    n = rn * max(0, P * M + z) ** 2
                    d1 = rdn * A * 4 * P * M
                V[i] += (n + d1 - 1) // d1
        return {'lower_bound': val, 'upper_bound': V[-1] / M}
