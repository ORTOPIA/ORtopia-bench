import math
import numpy as np
from decimal import Decimal as D, localcontext
from scipy.integrate import quad_vec
from scipy.optimize import brentq
from scipy.special import exprel, roots_legendre

class LeftTailValue:
    """Evaluate the deficit and its derivative up to a common scale.

    Write m=mu/r and z=(cap-score)/bonus. The transformed deficit has
    Laplace transform proportional to exp(K(s))/s**2, where
    K(s)=m*integral_0^1 (exp(-s*u)-1)/u du. The derivative instead has
    denominator s. A real saddle tilt factors out exp(s*z+K(s)); only the
    remaining order-one Fourier integral is computed on the linear scale.
    """

    def __init__(self, intensity_ratio, order=64, cutoff=14):
        self.intensity_ratio = intensity_ratio
        self.cutoff = cutoff
        nodes, weights = roots_legendre(order)
        self.nodes = (nodes + 1) / 2
        self.weights = weights / 2
        self.unit_value = self._invert(1.0) if intensity_ratio < 4 else None

    def _invert(self, deficit):
        ratio = self.intensity_ratio
        nodes = self.nodes
        weights = self.weights
        tilt = brentq(lambda rate: ratio * exprel(-rate) - deficit, 0.0, max(2.0, ratio / deficit), xtol=1e-13)
        tilted_weights = ratio * weights * np.exp(-tilt * nodes)
        scale = math.sqrt(float(tilted_weights @ nodes))
        log_factor = tilt * deficit + ratio * float(weights @ (np.expm1(-tilt * nodes) / nodes))
        weights_over_node = tilted_weights / nodes

        def integrand(scaled_frequency):
            frequency = scaled_frequency / scale
            phase = frequency * nodes
            real = -2 * float(weights_over_node @ np.sin(phase / 2) ** 2)
            imag = frequency * deficit - float(weights_over_node @ np.sin(phase))
            contour_point = complex(tilt, frequency)
            transform = np.exp(complex(real, imag)) / contour_point
            return np.array([(transform / contour_point).real, transform.real])
        values, error = quad_vec(integrand, 0.0, self.cutoff, epsabs=1e-13, epsrel=2e-12)
        if np.min(values) <= 0 or error > 1e-08 * np.min(values):
            raise ArithmeticError('Laplace inversion lost accuracy')
        correction = log_factor - math.log(math.pi * scale)
        return tuple((correction + math.log(value) for value in values))

    def evaluate(self, deficit):
        if deficit <= 0:
            return (-math.inf, -math.inf)
        return self._invert(deficit)

def solve_equal_rate(mu, baseline, discount, cost, revenue, *, order=64, cutoff=14):
    """Return the initial promise and the continuous-time principal payoff."""
    bonus = cost / (mu - baseline)
    cap = baseline * bonus / discount
    surplus = (mu * revenue - cost) / discount
    terminal = baseline * revenue / discount
    spread = (mu - baseline) * (revenue - bonus) / discount
    if spread <= 0:
        return (0.0, terminal)
    if cap <= 0:
        return (0.0, surplus)
    intensity_ratio = mu / discount
    limit = baseline / discount
    if limit <= 1:
        power = 1 + intensity_ratio
        initial_slope = spread * power / cap
        if initial_slope <= 1:
            return (0.0, terminal)
        log_fraction = -math.log(initial_slope) / intensity_ratio
        promise = -cap * math.expm1(log_fraction)
        return (promise, terminal - spread * math.expm1(power * log_fraction) - promise)
    evaluator = LeftTailValue(intensity_ratio, order, cutoff)
    log_boundary, log_derivative = evaluator.evaluate(limit)
    log_slope_multiplier = math.log(spread / bonus) - log_boundary
    if log_slope_multiplier + log_derivative <= 0:
        return (0.0, terminal)

    def optimality(promise):
        deficit = limit - promise / bonus
        return log_slope_multiplier + evaluator.evaluate(deficit)[1]
    upper = min(bonus, cap)
    while optimality(upper) > 0:
        upper = min(2 * upper, cap)
    promise = brentq(optimality, 0.0, upper, xtol=1e-11, rtol=1e-13)
    log_deficit, _ = evaluator.evaluate(limit - promise / bonus)
    payoff = terminal - spread * math.expm1(log_deficit - log_boundary) - promise
    return (promise, payoff)

def initial_promise(data):
    mu, baseline, discount, agent_discount, cost, revenue = (float(data[key]) for key in ('mu', 'mu_low', 'r', 'rho', 'c', 'R'))
    return solve_equal_rate(mu, baseline, discount, cost, revenue)[0]

def compute_bounds(instance):
    with localcontext() as ctx:
        ctx.prec = 60
        mu, mu0, c, r, Rv = [D(str(instance[k])) for k in ['mu', 'mu_low', 'c', 'r', 'R']]
        beta = c / (mu - mu0)
        cap = mu0 * beta / r
        w0 = D(str(initial_promise(instance)))
        k = D('3.8')
        assert mu0 * beta * k + mu * ((-k * beta).exp() - 1) - r < 0
        ruin = (-k * w0).exp() + mu / r * (-k * cap).exp()
        v = (mu * Rv - c) / r - w0 - ((mu - mu0) * Rv - c) / r * ruin
        return {'lower_bound': v}
