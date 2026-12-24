import math
from decimal import Decimal as D, localcontext
from scipy.integrate import solve_ivp

def hitting_transform(mu, rho, rate, beta, ceiling, tolerance):
    """Return log f(W), where f(W)/f(F) discounts first passage down to F.

    Normalize f(ceiling)=1 and solve backward by steps of beta. The
    generator equation is (rho*W-mu*beta)*f'(W) +
    mu*(f(min(W+beta,ceiling))-f(W)) = rate*f(W).
    """
    from scipy.integrate import solve_ivp
    segments = []
    previous = None
    initial = 1.0
    steps = math.ceil(ceiling / beta)
    for index in range(steps):
        start = index * beta
        end = min((index + 1) * beta, ceiling)
        if end <= start:
            break

        def derivative(distance, values):
            delayed = 1.0 if previous is None else previous(distance - beta)[0]
            current = values[0]
            drift = mu * beta - rho * (ceiling - distance)
            return [(rate * current + mu * (current - delayed)) / drift]
        result = solve_ivp(derivative, (start, end), [initial], method='DOP853', dense_output=True, rtol=tolerance, atol=tolerance * 0.01)
        if not result.success:
            raise ArithmeticError(result.message)
        previous = result.sol
        segments.append(previous)
        initial = float(result.y[0, -1])

    def log_transform(promise):
        distance = min(ceiling, max(0.0, ceiling - promise))
        index = min(int(distance / beta), len(segments) - 1)
        return math.log(float(segments[index](distance)[0]))
    return log_transform

def maximize_on_grid(function, lower, upper, count):
    """Bracket local optima, then refine each bracket deterministically."""
    from scipy.optimize import minimize_scalar
    if lower == upper:
        return (lower, function(lower))
    grid = [lower + (upper - lower) * index / count for index in range(count + 1)]
    values = [function(point) for point in grid]
    best = max(zip(grid, values), key=lambda item: item[1])
    for index in range(1, count):
        if values[index] >= values[index - 1] and values[index] >= values[index + 1]:
            if values[index] == values[index - 1] == values[index + 1]:
                continue
            incumbent = minimize_scalar(lambda point: -function(point), method='bounded', bounds=(grid[index - 1], grid[index + 1]), options={'xatol': 1e-09})
            if incumbent.success and -incumbent.fun > best[1]:
                best = (float(incumbent.x), -float(incumbent.fun))
    return best

def capped_policy(mu, rho, rate, beta, cap, effort_cost, surplus, start_cost, baseline, tolerance=2e-11):
    """Optimize the initial promise, exit floor, and deterministic restart rule."""
    equilibrium = mu * beta / rho
    scale = beta * math.sqrt(mu / rho)
    ceiling = min(cap, 8.0 * scale, 0.9 * equilibrium, 2000 * beta)
    if ceiling <= 0:
        raise ArithmeticError('No positive continuation range')
    log_transform = hitting_transform(mu, rho, rate, beta, ceiling, tolerance)
    active_value = surplus / rate

    def hit(promise, floor_log):
        return math.exp(min(0.0, log_transform(promise) - floor_log))

    def optimize_at_floor(floor):
        floor_log = log_transform(floor)

        def suspension_value(restart):
            if restart <= floor or floor == 0.0:
                return 0.0
            cooldown = math.log(restart / floor) / rho
            discount = math.exp(-rate * cooldown)
            hit_probability = hit(restart, floor_log)
            denominator = -math.expm1(-rate * cooldown) + discount * (1 - hit_probability)
            return max(0.0, discount * (active_value * (1 - hit_probability) - start_cost) / denominator)
        target, suspended = maximize_on_grid(suspension_value, floor, ceiling, 24)

        def initial_value(initial):
            loss = hit(initial, floor_log) * (active_value - suspended)
            return baseline + active_value - start_cost - initial - loss
        initial, value = maximize_on_grid(initial_value, floor, ceiling, 24)
        return (value, initial, target, suspended)
    floor, _ = maximize_on_grid(lambda level: optimize_at_floor(level)[0], 0.0, ceiling, 24)
    value, initial, restart, suspended_value = optimize_at_floor(floor)
    return (initial, ceiling)

def solve(instance):
    mu = float(instance['mu'])
    base = float(instance['base_rate'])
    rate = float(instance['r'])
    rho = float(instance['rho'])
    reward = float(instance['event_reward'])
    cost = float(instance['work_cost'])
    effort_cost = float(instance['effort_cost'])
    start_cost = float(instance['start_cost'])
    cap = float(instance['W_cap'])
    beta = effort_cost / (mu - base)
    baseline = base * reward / rate
    surplus = (mu - base) * reward - cost
    return capped_policy(mu, rho, rate, beta, cap, effort_cost, surplus, start_cost, baseline)

def compute_bounds(instance):
    with localcontext() as ctx:
        ctx.prec = 60
        r, mu, b, w, c, sc = [D(str(instance[k])) for k in ['r', 'mu', 'effort_cost', 'event_reward', 'work_cost', 'start_cost']]
        w0, cap = map(lambda x: D(str(x)), solve(instance))
        beta = b / mu
        k = r / (mu * beta * beta)
        assert 0 < w0 < cap < b / r
        ruin = (-k * w0 * w0).exp() + mu / r * (-k * cap * cap).exp()
        value = (mu * w - c) / r * (1 - ruin) - sc - w0
        return {'lower_bound': value, 'upper_bound': (mu * w - c) / r - sc}
