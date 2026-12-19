import argparse
import json
import math
from fractions import Fraction as Rat
from functools import lru_cache
from pathlib import Path


MODEL = '47fd9af48a0eea73ae5f3ecc4cfae3f59d6cb2f2b90ed136ef970ed3b50380a3'
FORMAT = 'P2-reciprocal-normal-tail-v1'
Q = 1 << 192
SCALE = 10**20
HALF = Rat(1, 2)


def ceil_div(a, b):
    return -((-a) // b)


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = Rat(lo)
        self.hi = self.lo if hi is None else Rat(hi)
        if self.hi < self.lo:
            raise ArithmeticError('empty enclosure')

    def __add__(self, other):
        other = box(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        other = box(other)
        ends = (self.lo * other.lo, self.lo * other.hi,
                self.hi * other.lo, self.hi * other.hi)
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = box(other)
        if other.lo <= 0 <= other.hi:
            raise ArithmeticError('division interval contains zero')
        return self * Interval(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return box(other) / self

    def sqrt(self):
        def floor_root(x):
            return math.isqrt(x.numerator * Q**2 // x.denominator)
        return Interval(Rat(floor_root(self.lo), Q), Rat(floor_root(self.hi) + 1, Q))

    def magnitude(self):
        return max(abs(self.lo), abs(self.hi))

    def display(self):
        def decimal(n):
            whole, frac = divmod(abs(n), SCALE)
            return ('-' if n < 0 else '') + f'{whole}.{frac:020d}'
        return [decimal(math.floor(self.lo * SCALE)), decimal(math.ceil(self.hi * SCALE))]


def box(value):
    return value if isinstance(value, Interval) else Interval(value)


def arctan_inverse(n):
    total = sum(Rat((-1)**j, (2*j + 1) * n**(2*j + 1)) for j in range(48))
    return Interval(total, total + Rat(1, 97 * n**97))


PI = 16 * arctan_inverse(5) - 4 * arctan_inverse(239)
PHI_ZERO = 1 / (2 * PI).sqrt()


@lru_cache(maxsize=2048)
def normal_point(j):
    # z=j/Q >= 0. Sum exp(-z^2/2) and its termwise integral from 0 to z.
    if j < 0:
        raise ArithmeticError('positive normal argument required')
    if j >= 10 * Q:
        # e^5>100 from its positive series, and 1-Phi(z)<phi(z)/z.
        eps = Rat(1, 10**20)
        return Interval(1 - eps, 1), Interval(0, eps)
    term_lo = term_hi = Q
    exp_lo = exp_hi = Q
    avg_lo = avg_hi = Q
    square = j*j
    n = 0
    while True:
        n += 1
        denom = 2 * Q**2 * n
        term_lo = term_lo * square // denom
        term_hi = ceil_div(term_hi * square, denom)
        low = term_lo // (2*n + 1)
        high = ceil_div(term_hi, 2*n + 1)
        if n % 2:
            exp_lo -= term_hi
            exp_hi -= term_lo
            avg_lo -= high
            avg_hi -= low
        else:
            exp_lo += term_lo
            exp_hi += term_hi
            avg_lo += low
            avg_hi += high
        if n > 50 and term_hi <= 4:
            break
    # Terms now decrease in magnitude. The last magnitude bounds both remainders.
    density = PHI_ZERO * Interval(Rat(exp_lo-term_hi, Q), Rat(exp_hi+term_hi, Q))
    avg = Interval(Rat(avg_lo-term_hi, Q), Rat(avg_hi+term_hi, Q))
    cdf = HALF + PHI_ZERO * Rat(j, Q) * avg
    return cdf, density


def normal(z):
    z = box(z)
    left_cdf, left_phi = normal_point(math.floor(z.lo * Q))
    right_cdf, right_phi = normal_point(math.ceil(z.hi * Q))
    return (Interval(max(HALF, left_cdf.lo), min(1, right_cdf.hi)),
            Interval(max(0, right_phi.lo), left_phi.hi))


def float_cdf(z):
    return 0.5 * math.erfc(-z / math.sqrt(2.0))


def propose_lambda(moment):
    lo, hi = moment, 2 * moment
    for _ in range(55):
        mid = (lo + hi) / 2
        if mid * float_cdf(1 / mid) < moment:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def multiplier(moment):
    # The proposal has no evidentiary role until its residual has been enclosed.
    center = Rat(propose_lambda(float((moment.lo + moment.hi) / 2)))
    cdf, _ = normal(1 / center)
    error = 2 * (center * cdf - moment).magnitude()
    return Interval(max(moment.lo, center-error), min(2*moment.hi, center+error))


def propose_precision(s, e, k, rho):
    s, e, k, rho = map(float, (s, e, k, rho))
    lo, hi = 0.0, 1.0
    for _ in range(52):
        t = (lo + hi) / 2
        moment = k * math.sqrt((1-t)*(1+t)) / (s * t**3)
        lam = propose_lambda(moment)
        cdf = float_cdf(1 / lam)
        derivative = (rho*s*s*t/math.hypot(s*t, e) - k/t**2
                      - (k/s)**2*(3-2*t*t)/(t**7*cdf))
        if derivative < 0:
            lo = t
        else:
            hi = t
    return Rat((lo + hi) / 2)


def interior_data(t, s, e, k):
    t = box(t)
    square = t*t
    rem = (1-square).sqrt()
    moment = k*rem / (s*square*t)
    lam = multiplier(moment)
    cdf, density = normal(1/lam)
    second = (1+lam*lam)*cdf + lam*density
    first = cdf + lam*density
    return {'L': moment, 'lambda': lam, 'F': cdf, 'phi': density,
            'E_alpha': first, 'E_alpha_squared': second, 'G': first-second/2,
            'd': s*rem, 'D': (s*s*square + e*e).sqrt(), 'Gamma': k*(1/t-1)}


def cost_certificate(rho):
    cdf, density = normal(rho)
    p = 1-cdf
    total = rho/density
    c = total*cdf
    emergency_gap = total*p
    if c.lo <= 0 or emergency_gap.lo <= 0 or emergency_gap.hi >= 1:
        raise ArithmeticError('strict primitive-cost inequalities not enclosed')
    return {'v': '0', 'c': c.display(), 'c_prime': total.display(),
            'sales_price': (1+c).display(), 'c_prime_minus_c': emergency_gap.display(),
            'fractile': p.display(), 'fractile_normal_quantile_exact': str(-rho),
            'rho_forward_exact': str(rho),
            'identity': '(c_prime-v)*phi(Phi_inverse(p))=(R/phi(R))*phi(-R)=R'}


def numeric(name, record):
    value = record[name]
    if isinstance(value, bool) or not isinstance(value, (str, int, float)):
        raise ValueError('expected a numeric parameter for ' + name)
    return Rat(str(value))


def solve(par):
    m = numeric('mu_theta', par)
    s = numeric('sigma_theta', par)
    e = numeric('sigma_epsilon', par)
    info, costs = par['information_cost'], par['operations_costs']
    if info['family'] != 'reciprocal' or costs['family'] != 'normal_tail_inverse':
        raise ValueError('unsupported primitive family')
    k, rho = numeric('k', info), numeric('rho', costs)
    if min(s, k, rho) <= 0 or e < 0:
        raise ValueError('requires S,k,R>0 and e>=0')
    d1sq = s*s+e*e
    d1 = box(d1sq).sqrt()
    endpoint_value = m+HALF-rho*d1
    coarse_upper = m+HALF-rho*e
    endpoint_sign = (rho*s*s)**2 - (k+(k/s)**2)**2 * d1sq
    endpoint = endpoint_sign <= 0
    cert = {
        'operations': cost_certificate(rho), 'endpoint_derivative_sign_witness_exact': str(endpoint_sign),
        'sign_witness_formula': '(R*S^2)^2-(k+k^2/S^2)^2*(S^2+e^2)',
        'first_best_upper_bound': str(coarse_upper), 'constant_menu_value': endpoint_value.display(),
        'outer_upper_bound': 'For any feasible induced t, Pi<=m+1/2-C(t). C=1/2-G+Gamma+R*D, with G(1)=1/2 at the endpoint. C is 2*k strongly convex.',
        'participation': {'seller_net_at_induced_precision_exact': '0', 'scope': 'ex ante'},
        'moment_finiteness': 'The selected commission has at most linear growth and the truthful utility at most quadratic growth at every feasible precision.'}
    actions = {'type_report_domain': 'x,r in R', 'report_given_type_x': 'x',
               'effort_given_report_r': 'alpha(r)', 'wage_given_sales_X_and_report_r': 'alpha(r)*X+beta(r)',
               'production_derived_at_truth': 'x+alpha(x)-R*D(t)',
               'participation': 'weakly individually rational at acceptance'}
    if endpoint:
        actions.update({'t': '1', 'alpha(r)': '1', 'beta(r)': str(-m-HALF), 'U(x)': 'x-m',
                        'posterior_mean': str(m), 'signal': 'no-information limit at included endpoint'})
        cert.update({'IC1': 'All reports earn x-m, with optimized effort 1.',
                     'IC2': 'Fixed-menu net payoff is -k*(1/w-1). Its unique maximizer on (0,1] is 1.',
                     'attainment': 'IR binds and the effort contribution equals its upper bound 1/2. The nonpositive endpoint derivative minimizes C at 1.',
                     'nonnegativity': 'alpha(r)=1>0 for all r'})
        value = endpoint_value
        exact_value = 'm+1/2-R*sqrt(S^2+e^2)'
        status = 'globally_optimal_endpoint'
    else:
        q = propose_precision(s, e, k, rho)
        trial = interior_data(q, s, e, k)
        derivative = (rho*s*s*q/trial['D'] - k/q**2
                      - (k/s)**2*(3-2*q*q)/(q**7*trial['F']))
        magnitude = derivative.magnitude()
        radius = magnitude/(2*k)
        t = Interval(max(0, q-radius), min(1, q+radius))
        if not 0 < t.lo <= t.hi < 1:
            raise ArithmeticError('trial residual insufficient to isolate interior root')
        trial_value = m+trial['G']-trial['Gamma']-rho*trial['D']
        gain = magnitude**2/(4*k)
        opt = interior_data(t, s, e, k)
        slope = opt['lambda']/opt['d']
        threshold = m-1/slope
        offset = opt['Gamma']-opt['E_alpha_squared']/(2*slope)
        direct = m+opt['G']-opt['Gamma']-rho*opt['D']
        value = Interval(max(endpoint_value.lo, trial_value.lo, direct.lo),
                         min(coarse_upper, trial_value.hi+gain, direct.hi))
        exact_value = 'm+G(t)-Gamma(t)-R*D(t) at the unique root specified in actions'
        status = 'globally_optimal_exact_implicit'
        actions.update({
            't': 'unique t in (0,1) with R*S^2*t/D(t)-k/t^2-(k/S)^2*(3-2*t^2)/(t^7*F)=0',
            'definitions': {'D(t)': 'sqrt(S^2*t^2+e^2)', 'd(t)': 'S*sqrt(1-t^2)',
                            'L': 'k*sqrt(1-t^2)/(S*t^3)',
                            'lambda': 'unique positive root of lambda*Phi(1/lambda)=L',
                            'F': 'Phi(1/lambda)', 'b': 'lambda/d(t)', 'h': 'm-1/b',
                            'J': '(1+lambda^2)*F+lambda*phi(1/lambda)',
                            'K': 'Gamma(t)-J/(2*b)', 'G(t)': 'F+lambda*phi(1/lambda)-J/2'},
            'alpha(r)': 'b*max(0,r-h)', 'U(x)': 'b*max(0,x-h)^2/2+K',
            'beta(r)': 'U(r)-r*alpha(r)-alpha(r)^2/2',
            'signal_noise_variance': 'S^2*t^2/(1-t^2)',
            'coefficient_enclosures': {'t': t.display(), 'lambda': opt['lambda'].display(),
                                       'b': slope.display(), 'h': threshold.display(), 'K': offset.display()}})
        cert.update({
            'trial_precision_exact': str(q), 'trial_derivative_C': derivative.display(),
            'trial_attainable_value': trial_value.display(), 'gain_bound_over_trial': box(gain).display(),
            'root_error_bound_from_trial': box(radius).display(),
            'optimal_moments': {key: opt[key].display() for key in ('L', 'F', 'E_alpha', 'E_alpha_squared')},
            'IC1': 'The gap U(x)-U(r)-alpha(r)*(x-r) is nonnegative by convexity. Equality occurs for x=r or when both types are at or below h.',
            'IC2': 'Holding b,h,K fixed, W_prime(w)=k/w^2-b*S^2*w*Phi((m-h)/d(w)). W_prime(t)=0 by the moment equation. W_double_prime<=-2*k and W is continuous at 1, so W(t)-W(w)>=k*(w-t)^2 throughout (0,1].',
            'nonnegativity': 'alpha=0 on (-infinity,h] and alpha>0 on (h,infinity)',
            'attainment': 'E[U(M_t)]=J/(2*b)+K=Gamma(t). The commission maximizes the relaxed integrand at every type and satisfies its moment equality. The exact menu therefore achieves the original global upper bound.'})
    return {'status': status, 'parameters': par, 'actions': actions,
            'objective': {'exact': exact_value, 'global_value_enclosure': value.display()}, 'certificate': cert}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--time-limit',type=int,default=3600)
    args=parser.parse_args()
    if not 0<args.time_limit<=3600:parser.error('limit must be in (0,3600]')
    import time
    started=time.monotonic()
    data = json.loads(args.instance.read_text(encoding='utf-8'), parse_float=str)
    result = {'instance_id': data['instance_id'], 'mathematical_model_sha256': MODEL}
    if data.get('format') != FORMAT or data.get('mathematical_model_sha256') != MODEL:
        raise ValueError('unexpected model or input format')
    result.update(solve(data['parameters']))
    result['page_18'] = [{'parameter_id': row['parameter_id'], **solve(row['parameters'])}
                         for row in data.get('page_18', [])]
    if 'free_endpoint_menu' in data:
        from publication_check import free_endpoint_solution
        result.update(free_endpoint_solution(data))
    if 'paid_report_intervals' in data:
        if result['status']!='globally_optimal_exact_implicit':raise ValueError('informative acquisition required')
        from publication_check import explicit_menu
        result['paid_menu']=explicit_menu(data['paid_report_intervals'],max(1,args.time_limit-(time.monotonic()-started)))
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
