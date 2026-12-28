import argparse
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path


MODEL = 'ca0a4776d15939a85c3b163a53499e2fa758182d553dd3bdb89adc76ef2a1e8d'
TIERS = {'small': (1, 3), 'medium': (2, 4), 'large': (4, 3)}
PRIMITIVES = ('d', 'mu', 'xi', 'c', 'epsilon')
VECTORS = ('lambda_hat', 'lambda_bar', 'lambda_tilde', 'mu_tilde', 'm_tilde', 'd_tilde', 'c_tilde', 'b', 'kappa', 'x_hat')
LIMITS = [
    'Per-instance certification covers the frozen economic template, generator domain and parent-projected reflected diffusion. The seed and the other nine files are outside this CLI.',
    'Process feasibility and adaptation are proved at the level of the specified Brownian law and reflection map. No sample path, realized service sequence, finite queue delay guarantee or heavy-traffic limit is measured.',
    'The interval checks use exact rational arithmetic. An inconclusive enclosure fails verification. The reader accepts up to one MiB of instance JSON and eight MiB of solution JSON.',
    'Citation checks cover core supplied-model anchors. Primary PDF page contents, the companion, optional explanatory prose, execution provenance and runtime are outside the mathematical certificate.'
]


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def wire(x):
    if isinstance(x, Q):
        return x.numerator if x.denominator == 1 else str(x)
    if isinstance(x, (tuple, list)):
        return [wire(v) for v in x]
    if isinstance(x, dict):
        return {k: wire(v) for k, v in x.items()}
    return x


def same(actual, expected, label):
    # JSON equality here distinguishes booleans from integer coefficients.
    need(json.dumps(actual, sort_keys=True) == json.dumps(wire(expected), sort_keys=True), 'Mismatch in ' + label)


def fields(record, expected, label):
    need(type(record) is dict, 'Expected object for ' + label)
    for key, value in expected.items():
        same(record[key], value, label + '.' + key)


def rational(x):
    if type(x) is int:
        need(x.bit_length() <= 8192, 'Integer exceeds verifier arithmetic budget')
        return Q(x)
    need(type(x) is str and 0 < len(x) <= 2048, 'Expected exact rational')
    parts = x.split('/')
    need(len(parts) in (1, 2), 'Invalid fraction')
    for i, part in enumerate(parts):
        digits = part[1:] if i == 0 and part.startswith('-') else part
        need(digits.isascii() and digits.isdigit(), 'Invalid rational digits')
    return Q(x)


def interval(x, label):
    need(type(x) is list and len(x) == 2, 'Wrong interval shape in ' + label)
    l, h = map(rational, x)
    need(l <= h, 'Reversed interval in ' + label)
    return l, h


def dot(x, y):
    need(len(x) == len(y), 'Mismatched inner product')
    return sum((a*b for a, b in zip(x, y)), Q(0))


def read_json(path, limit):
    def unique(pairs):
        obj = {}
        for key, value in pairs:
            need(key not in obj, 'Duplicate JSON key')
            obj[key] = value
        return obj

    def reject_number(s):
        raise ValueError('Expected the frozen integer or fraction encoding')

    with path.open('rb') as stream:
        data = stream.read(limit + 1)
    need(len(data) <= limit, 'Designated JSON exceeds size budget')
    obj = json.loads(data.decode('utf-8'), object_pairs_hook=unique, parse_float=reject_number, parse_constant=reject_number)
    need(type(obj) is dict, 'Expected a JSON object')
    return obj, len(data)


def proportional_sample(values, low, high):
    # The first unnormalized sample is a small integer. Test all its possible values.
    for first in range(low, high + 1):
        raw = [first*v/values[0] for v in values]
        if len(set(raw)) == len(raw) and all(v.denominator == 1 and low <= v <= high for v in raw):
            return True
    return False


def reconstruct(case, sol, size, checks):
    tier = case['tier']
    need(tier in TIERS, 'Unknown tier')
    count, cases = TIERS[tier]
    name = case['instance_id']
    need(name in [f'{tier}_{j:02d}' for j in range(1, cases + 1)], 'Unexpected case identifier')
    fields(case, {'paper': 25, 'model_sha256': MODEL, 'I': count, 'economic_family': 'separable_linear_price_reciprocal_lead'}, 'instance')
    need(sol['status'] in ('optimal','optimal_certified'),'Unrecognized certification status')
    fields(sol, {'instance_id': name, 'model_sha256': MODEL}, 'solution')

    def vector(key):
        v = case[key]
        need(type(v) is list and len(v) == count, 'Wrong primitive dimension for ' + key)
        return list(map(rational, v))

    leads, mu, xi, c, eps = [vector(key) for key in PRIMITIVES]
    B = vector('lead_demand_numerators')
    P = rational(case['price_ceiling'])
    K = rational(case['K_prime'])
    parent_K = rational(case['K'])
    need(P > 0 and min(B) > 0 and min(leads) > 0 and min(mu) > 0 and min(xi) >= 0, 'Economic or service domain violation')
    need(all(v == 0 for v in eps) and min(c) > 0, 'Hard-guarantee or generated cost domain violation')
    goods = [f'good_{j}' for j in range(1, count + 1)]
    predicates, demand, inverse = [], [], []
    for j, b0 in enumerate(B, 1):
        predicates.extend([f'Ge(p_{j},0)', f'Le(p_{j},{P})'])
        demand.append(f'(({b0})/(1+d_{j}))*(1-p_{j}/({P}))')
        inverse.append(f'({P})*(1-lambda_{j}*(1+d_{j})/({b0}))')
    same(case['economic_definition'], {'price_membership': 'And(' + ','.join(predicates) + ')', 'demand': demand, 'inverse_demand': inverse, 'goods': goods}, 'complete economic functions')
    same(case['stochastic_setting'], {'parent_driver': 'I-dimensional standard Brownian motion', 'initial_value': 'X(0)=0 almost surely', 'filtration': 'generated by X'}, 'parent law')
    same(case['X_w'], {'standard_description': 'standard Brownian motion', 'variance_description': 'infinitesimal variance sigma_w_squared', 'status': 'normalized parent projection in (25)'}, 'workload driver record')

    T = [b0/(1+d) for b0, d in zip(B, leads)]
    hat = [t/2 for t in T]
    N = sum(hat)
    need(N.denominator == 1, 'Generated market size must be integral')
    n = isqrt(N.numerator)
    need(n*n == N, 'Market size is not a square')
    shares = [h/N for h in hat]
    reference = name in ('small_01', 'small_02')
    double = name in ('medium_01', 'large_03')
    tuned = reference or double
    need(n in ((10,) if reference else (24, 32, 40, 48, 64)), 'Market scale differs from fixed generator')
    need(P.denominator == 1 and 2 <= P <= 7 and (not reference or P == 2), 'Price ceiling differs from fixed generator')
    need(proportional_sample(shares, 2, 21) and proportional_sample(leads, 5, 20), 'Shares or leads cannot arise from the specified samples')
    rho = Q(n+1, n) if tuned else Q(1)
    need(mu == [N*rho]*count, 'Common service rate does not match the generated case')
    expected_q = 2 if double else 1
    need(xi == [expected_q*rho-1]*count, 'Service dispersion differs from case design')
    need(K == (1 if name in ('small_02', 'large_03') else 3) and parent_K == 3*rho*max(shares), 'Action bounds differ from case design')

    # On the common-rate capacity slice sum(bar)=mu[0]. Strict concavity
    # makes the feasible point with equal marginal revenues its unique optimum.
    bar = [mu[0]*s for s in shares]
    means = [1/r for r in mu]
    utilization = dot(means, bar)
    grad_hat = [P*(1-2*x/t) for x, t in zip(hat, T)]
    grad_bar = [P*(1-2*x/t) for x, t in zip(bar, T)]
    multiplier = grad_bar[0]*mu[0]
    need(utilization == 1 and sum(shares) == 1 and not any(grad_hat) and grad_bar == [multiplier*m for m in means], 'Nominal KKT equations failed')
    prices = []
    for rates in (hat, bar):
        pp = [P*(1-x/t) for x, t in zip(rates, T)]
        need(all(0 < p < P for p in pp) and [t*(1-p/P) for t, p in zip(T, pp)] == rates, 'Nominal inverse or interior condition failed')
        prices.append(pp)
    mt = [N/r for r in mu]
    mut = [1/m for m in mt]
    lt = [x/N for x in bar]
    dt = [d*n for d in leads]
    ct = [v*n for v in c]
    b = [v*d for v, d in zip(lt, dt)]
    H = dot(mt, b)
    need(H in ((Q(1, 2),) if tuned else tuple(Q(j, 8) for j in range(3, 7))), 'Workload width differs from case design')
    kap = [(h-x)/n for h, x in zip(hat, bar)]
    k = dot(mt, kap)
    diag = [P*N/t for t in T]
    need(min(diag) > 0, 'Normalized Hessian coefficient is not positive definite')
    inv_m = [m/z for m, z in zip(mt, diag)]
    a = 1/dot(mt, inv_m)
    var_s = [v*z for v, z in zip(lt, xi)]
    var = [v+s for v, s in zip(lt, var_s)]
    q = dot([m*m for m in mt], var)
    shares_of_q = [m*m*v/q for m, v in zip(mt, var)]
    need(q == expected_q and sum(shares_of_q) == 1, 'Projected quadratic variation failed')
    costs = [v*r for v, r in zip(ct, mut)]
    raw_costs = [v*r for v, r in zip(c, mu)]
    g = costs[-1]
    need(costs == sorted(costs, reverse=True) and raw_costs == [n*v for v in costs], 'Expediting order or scaling failed')
    need(costs == [g+(count-1-i)*P/16 for i in range(count)], 'Incorrect generated class charges')
    if tuned:
        need(k == -1/rho and q+H*k > 0 and g == 2*a*H*k*k/(q+H*k), 'Tuned endpoint condition failed')
    else:
        need(k == 0 and g/P in [Q(j, 8) for j in range(3, 9)], 'Tangent case parameters differ')
    need(g > 0 and H > 0 and a > 0 and 0 <= -k <= K, 'Unsupported HJB domain')
    A = [[z if i == j else 0 for j in range(count)] for i, z in enumerate(diag)]
    derived = {'lambda_hat': hat, 'lambda_bar': bar, 'Lambda': N, 'lambda_tilde': lt, 'mu_tilde': mut, 'm_tilde': mt, 'd_tilde': dt, 'c_tilde': ct, 'b': b, 'w_tilde': H, 'kappa': kap, 'x_hat': shares, 'A': A, 'alpha_w': a, 'kappa_w': k, 'sigma_w_squared': q, 'sigma_w': 1 if q == 1 else 'sqrt(2)'}
    same(case['derived'], derived, 'instance coefficient chain')
    if sol.get('feedback',{}).get('type')=='rational':
        claims=dict(sol['derived'])
        if 'g' in claims:need(rational(claims.pop('g'))==g,'Expediting charge')
        same(claims,derived,'solution coefficient chain')
        slope=[a*v for v in inv_m]
        intercept=[s*k-h for s,h in zip(slope,kap)]
        lift=sol['class_reconstruction']
        same(lift['theta_slope'],slope,'class feedback slope')
        same(lift['theta_intercept'],intercept,'class feedback intercept')
        if 'Z_slope' in lift:same(lift['Z_slope'],[v/H for v in b],'state lift')
        need(lift.get('expedited_class',lift.get('expedite_class'))==count,'Expedited class')
        need(rational(lift.get('D_I_per_U',lift.get('D_per_U')))==mut[-1],'Expediting units')
        for u in (-K,K):
            theta=[s*u+t for s,t in zip(slope,intercept)]
            adjusted=[x-n*v for x,v in zip(bar,theta)]
            need(dot(mt,theta)==u and max(map(abs,theta))<=parent_K and all(0<x<t for x,t in zip(adjusted,T)),
                'Class box or demand')
            need([z*(v+h) for z,v,h in zip(diag,theta,kap)]==[a*(u+k)*m for m in mt],'Class lift')
        economic=sol['economic_certificate']
        same(economic['lambda_hat'],hat,'Unconstrained rates')
        same(economic['lambda_bar'],bar,'Nominal rates')
        return a,k,K,q/2,g,H,slope,intercept
    same(sol['derived'], derived, 'solution coefficient chain')
    lengths = {s: len(case[s]) for s in PRIMITIVES}
    dlengths = {s: len(case['derived'][s]) for s in VECTORS}
    rows = [len(row) for row in case['derived']['A']]
    slots = sum(lengths.values()) + sum(dlengths.values()) + sum(rows) + 8
    same(sol['dimensions'], {'products': count, 'primitive_vector_lengths': lengths, 'derived_vector_lengths': dlengths, 'A_row_lengths': rows, 'coefficient_slots': slots, 'price_coordinates': count, 'parent_Brownian_dimension': count, 'continuous_workload_dimension': 1, 'stationary_scalar_feedback_functions': 1, 'induced_scalar_processes_W_L_U': 3, 'state_time_discretization_points': 0, 'input_utf8_bytes': size}, 'dimensions')
    fields(sol['economic_certificate'], {'image_at_d': {'lower': [0]*count, 'upper': T}, 'price_hat': prices[0], 'price_bar': prices[1], 'gradient_hat': grad_hat, 'gradient_bar': grad_bar, 'capacity_multiplier': multiplier, 'full_utilization': utilization, 'rho_bar': [x*m for x, m in zip(bar, means)], 'revenue_hessian_diagonal': [-2*P/t for t in T], 'normalized_revenue_hessian_diagonal': [-2*z for z in diag], 'm_A_inverse_m': 1/a}, 'economic certificate')
    checks.append({'test': 'Template inversion, strict concavity, nominal KKT and scaling', 'products': count, 'slots': slots, 'instance_bytes': size, 'n': n, 'P': P, 'utilization': utilization, 'capacity_multiplier': multiplier, 'min_A_diagonal': min(diag), 'a': a, 'k': k, 'H': H, 'g': g})

    noise = sol['stochastic_certificate']
    fields(noise, {'arrival_variances': lt, 'service_variances_on_diffusion_scale': var_s, 'class_variances': var, 'X_w_quadratic_variation_rate': 1, 'W_quadratic_variation_rate': q, 'literal_double_application_rate': q*q, 'projection': 'X_w=sum m_tilde_i sqrt(class_variance_i) X_i/sqrt(q), using the same parent X in every reconstruction', 'independence': 'Use independent unit Poisson clocks for arrivals under demand time changes and mutually independent service primitives independent of the clocks.'}, 'noise certificate')
    laws = noise['service_laws_iid_by_class']
    need(type(laws) is list and len(laws) == count, 'Wrong service-law count')
    for law, mean, z in zip(laws, means, xi):
        times = [mean/2, mean*(1+2*z)]
        prob = [4*z/(1+4*z), 1/(1+4*z)]
        variance = dot(prob, [(t-mean)**2 for t in times])
        need(min(times) > 0 and min(prob) >= 0 and sum(prob) == 1 and dot(times, prob) == mean and variance == z*mean**2, 'Two-point service moment failure')
        same(law, {'times': times, 'probabilities': prob, 'mean': mean, 'variance': variance}, 'service distribution')
    checks.append({'test': 'Service moments and projection of independent standard parent coordinates', 'normalized_projection_squares': shares_of_q, 'workload_variance_rate': q, 'alternative_literal_rate': q*q, 'zero_drift_upper_push_rate': q/(2*H)})

    slope = [a*v for v in inv_m]
    intercept = [s*k-h for s, h in zip(slope, kap)]
    offset = -dot(diag, [v*v for v in kap])
    state = [v/H for v in b]
    expedite = [0]*(count-1)+[mut[-1]]
    need(dot(mt, slope) == 1 and dot(mt, intercept) == 0 and dot(mt, state) == dot(mt, expedite) == 1 and all(m*r == 1 for m, r in zip(mt, mut)), 'Projection of state, expediting, drift or allocation failed')
    need([v*H for v in state] == b and dot(ct, expedite) == g, 'Upper-bound class lift or charge failed')
    endpoints = []
    largest_adjustment = 0
    for u in (-K, K):
        theta = [s*u+t for s, t in zip(slope, intercept)]
        adjusted = [x-n*v for x, v in zip(bar, theta)]
        rel = [abs(n*v)/x for v, x in zip(theta, bar)]
        largest_adjustment = max(largest_adjustment, max(rel))
        need(dot(mt, theta) == u and max(map(abs, theta)) <= parent_K and all(0 < x < t for x, t in zip(adjusted, T)), 'Class box or adjusted demand endpoint failed')
        need([z*(v+h) for z, v, h in zip(diag, theta, kap)] == [a*(u+k)*m for m in mt], 'Class cost minimization KKT failed')
        raw = sum(z*(v*v+2*v*h) for z, v, h in zip(diag, theta, kap))
        need(raw == a*(u+k)**2+offset, 'Raw parent offset has wrong sign')
        endpoints.append({'action': u, 'theta': theta, 'adjusted_rates': adjusted, 'relative_abs_adjustments': rel})
    fields(sol['class_reconstruction'], {'theta_slope': slope, 'theta_intercept': intercept, 'action_endpoint_checks': endpoints, 'K': parent_K, 'K_prime': K, 'raw_cost_order': raw_costs, 'scaled_cost_order': costs, 'raw_parent_minus_workload_cost': offset, 'Z_per_W': state, 'D_per_U': expedite, 'relative_backlog': 'W/H for positive b_i, undefined for zero b_i', 'allocation_derived_from_parent_6': 'Y_i=m_tilde_i*(Z_i-Z_i(0)+integral theta_i ds-sqrt(class_variance_i)*X_i+D_i). Substitution gives the integrated class equations. Summing gives L by (25).'}, 'class reconstruction')
    checks.append({'test': 'Affine full-interval drift lift, proportional buffer lift and upper charge', 'max_relative_adjustment': largest_adjustment, 'raw_parent_minus_workload_cost': offset, 'aggregate_state_per_W': dot(mt, state), 'aggregate_expedite_per_U': dot(mt, expedite)})
    return a, k, K, q/2, g, H, slope, intercept


class Hamiltonian:
    def __init__(self, a, k, K, D, g):
        self.a, self.k, self.K, self.D, self.g = a, k, K, D, g
        self.switches = (2*a*(k-K), 2*a*(k+K))
        need(self.F(Q(0)) == 0, 'Unexpected shooting threshold')
        for l, h in self.pieces(g):
            s = self.action_slope(l, h)
            intercept = self.u(l)-s*l
            # The coefficients of F'=-u and the KKT signs certify the whole piece.
            need(2*(a*s*s-s) == -s and 2*a*s*(intercept+k)-intercept == -intercept, 'Hamiltonian derivative identity failed')
            for y in (l, h):
                u = intercept+s*y
                residual = 2*a*(u+k)-y
                need(u == self.u(y) and 0 <= u <= K, 'Invalid action on Hamiltonian piece')
                need((residual == 0) or (u == K and residual <= 0) or (u == -K and residual >= 0), 'Action does not minimize convex Hamiltonian')
        need(self.F(g) <= 0, 'Hamiltonian exceeds shooting threshold')

    def u(self, y):
        return max(-self.K, min(self.K, y/(2*self.a)-self.k))

    def F(self, y):
        u = self.u(y)
        return self.a*(u+self.k)**2-u*y

    def pieces(self, end):
        points = sorted({Q(0), end} | {y for y in self.switches if 0 < y < end})
        return list(zip(points, points[1:]))

    def action_slope(self, l, h):
        return (self.u(h)-self.u(l))/(h-l)

    @lru_cache(maxsize=256)
    def author_panels(self, beta, end):
        # This count checks the submitted trace metadata. It is independent of
        # the panel rule and the polynomial approximation used for the proof below.
        stack = self.pieces(end)
        count = 0
        while stack:
            l, h = stack.pop()
            mid, r = (l+h)/2, (h-l)/2
            p = beta-self.F(mid)
            need(p > 0, 'Trial meets Hamiltonian pole')
            s = self.action_slope(l, h)
            if 4*r*self.u(mid)+8*s*r*r > p/2:
                stack.extend([(l, mid), (mid, h)])
            else:
                count += 1
        return count

    @lru_cache(maxsize=384)
    def integral(self, beta, end, power, bits):
        # Bound D integral dy/(beta-F)^power. On x in [0,1] within a
        # panel, normalize the denominator to 1+z, z=A*x+B*x*x >= 0.
        # The integrated alternating binomial series brackets the result.
        need(beta > 0 and 0 <= end <= self.g and power in (1, 2), 'Invalid independent integral domain')
        stack = self.pieces(end)
        total_l = total_h = Q(0)
        grid = 1 << (bits+16)
        while stack:
            l, h = stack.pop()
            length = h-l
            p = beta-self.F(l)
            s = self.action_slope(l, h)
            need(p > 0, 'Nonpositive independent denominator')
            if s and self.k < 0 and beta == self.a*self.k**2:
                # On a free piece the denominator is a perfect square.
                shift = 2*self.a*self.k
                j = 2*power-1
                value = self.D*(4*self.a)**power*((l-shift)**(-j)-(h-shift)**(-j))/j
                total_l += value
                total_h += value
                continue
            if s == 0 and power == 2:
                value = self.D*length/(p*(beta-self.F(h)))
                total_l += value
                total_h += value
                continue
            A = length*self.u(l)/p
            B = s*length**2/(2*p)
            r = A+B
            need(min(A, B) >= 0 and p*(1+r) == beta-self.F(h), 'Piece polynomial mismatch')
            if r > Q(1, 4):
                m = (l+h)/2
                stack.extend([(l, m), (m, h)])
                continue
            factor = self.D*length/p**power
            target = length/(end*(1 << bits))
            moment = partial = Q(1)
            r_power = Q(1)
            for j in range(1, bits+160):
                r_power *= r
                if B:
                    # Integrate d[(A+2Bx) z^j]/dx to obtain int_0^1 z^j.
                    moment = ((A+2*B)*r_power-j*A*A*moment)/(2*B*(2*j+1))
                else:
                    moment = r_power/(j+1)
                need(0 <= moment <= r_power, 'Independent moment bound failed')
                term = moment if power == 1 else (j+1)*moment
                if j % 2:
                    partial -= term
                    if factor*term <= target:
                        lower = factor*partial*grid
                        upper = factor*(partial+term)*grid
                        total_l += Q(lower.numerator//lower.denominator, grid)
                        total_h -= Q((-upper.numerator)//upper.denominator, grid)
                        break
                else:
                    partial += term
            else:
                raise ValueError('Independent series precision budget exhausted')
        return total_l, total_h

    def at(self, beta, end, mode, bits):
        if mode == 'time':
            return self.integral(beta, end, 1, bits)
        m0, m1 = self.integral(beta, end, 2, bits)
        if mode == 'mass':
            return m0, m1
        # F'=-u gives R=beta*M-D*end/(beta-F(end)) exactly, including clipping.
        boundary = self.D*end/(beta-self.F(end))
        return max(Q(0), beta*m0-boundary), beta*m1-boundary

    def reported_error(self, beta, end, mode, bits):
        # Conservative maximum excess of EACH outward author endpoint. This
        # rejects uninformative submitted intervals without choosing a new tolerance.
        p = 1 if mode == 'time' else 2
        weight = self.a*(2*self.K+abs(self.k))**2 if mode == 'running' else Q(1)
        order = (bits+1)//2
        tail = Q(2**p, 4**(order+1))
        return Q(self.author_panels(beta, end), 1 << bits) + 2*tail*self.D*end*weight/beta**p

    def verify_integral(self, reported, bl, bh, end, mode, bits, label):
        l, h = interval(reported, label)
        need(0 <= l <= h, 'Negative submitted integral in ' + label)
        # Integrands in all three modes decrease in beta. The running weight
        # is fixed in slope coordinates and nonnegative.
        for extra in (24, 64, 120):
            low, _ = self.at(bh, end, mode, bits+extra)
            _, high = self.at(bl, end, mode, bits+extra)
            if l <= low and high <= h:
                need(l >= low-self.reported_error(bh, end, mode, bits) and h <= high+self.reported_error(bl, end, mode, bits), 'Interval exceeds the stated outward error in ' + label)
                return l, h
        raise ValueError('Could not prove containment of the independent ' + label + ' enclosure')


def verify_trace(model, H, shooting, checks):
    a, k, D, g = model.a, model.k, model.D, model.g
    top = a*k*k+g*D/H+1
    need(top > D*g/H, 'Initial upper bound proof failed')
    tol = Q(1, 1 << 36)
    fields(shooting, {'initial_upper': top, 'positive_lower_endpoint_required': True, 'absolute_width_target': tol}, 'shooting setup')
    trace = shooting['trace']
    need(type(trace) is list and 0 < len(trace) <= 160+6*180, 'Invalid shooting trace length')
    lo, hi = None, top
    trial = top/2
    bracket_count = refinements = attempt = panel_sum = 0
    for j, row in enumerate(trace):
        label = 'shooting trial ' + str(j+1)
        seeking = lo is None
        if seeking:
            bracket_count += 1
            need(bracket_count <= 160, 'Too many initial bracket trials')
            bits, phase = 66, 'bracket'
        else:
            need(hi-lo > tol and attempt < 6, 'Invalid refinement or stopping time')
            mid = (lo+hi)/2
            trial = (lo+mid)/2 if attempt % 2 else mid
            bits, phase = (66, 100, 160)[attempt//2], 'refine'
        count = model.author_panels(trial, g)
        fields(row, {'phase': phase, 'trial_beta': trial, 'panels': count, 'rounding_bits': bits, 'series_order': (bits+1)//2}, label)
        panel_sum += count
        tl, th = model.verify_integral(row['T_interval'], trial, trial, g, 'time', bits, label)
        sign = 1 if tl > H else (-1 if th < H else 0)
        same(row['T_minus_H_sign'], sign if sign else 'undecided', label+' sign')
        if sign > 0:
            lo = trial
        if sign < 0:
            hi = trial
        if sign and (not seeking or sign > 0):
            same(row['root_interval'], [lo, hi], label+' updated root bounds')
            need(0 < lo < hi, 'Invalid positive shooting bracket')
        else:
            need('root_interval' not in row, 'Spurious accepted interval')
        if seeking:
            trial /= 2
        elif sign:
            refinements += 1
            attempt = 0
        else:
            attempt += 1
    need(lo is not None and 0 < hi-lo <= tol and refinements <= 180, 'Incomplete shooting proof')
    fields(shooting, {'accepted_refinements': refinements, 'evaluations': len(trace)}, 'shooting counts')
    checks.append({'test': 'Independent monotone time-integral lower and upper bounds', 'bracket_trials': bracket_count, 'accepted_refinements': refinements, 'evaluations': len(trace), 'sum_of_verified_trace_panel_counts': panel_sum, 'shooting_interval': [lo, hi], 'width': hi-lo})
    return lo, hi


def check_ledger(sol):
    rows = sol['formula_sources']
    need(type(rows) is list, 'Missing formula ledger')
    ledger = {}
    for row in rows:
        item = row['item']
        need(type(item) is str and item and item not in ledger, 'Duplicate or empty ledger item')
        need(row['dictionary_key'] == 'model' and type(row['primary_page_from_supplied_review']) is int and type(row['anchor_in_supplied_model']) is str, 'Malformed model citation')
        ledger[item] = (row['primary_page_from_supplied_review'], row['anchor_in_supplied_model'])
    groups = [
        (8, r'\tag{26}', 'expected_cost time_average limsup running_cost upper_charge'),
        (8, r'\tag{25}', 'negative_drift noise_multiplier lower_push_sign upper_push_sign'),
        (7, r'\tag{16}', 'H lower_state_bound upper_state_bound'),
        (8, r'\tag{18}', 'lower_regulator_support upper_regulator_support'),
        (7, r'\tag{15}', 'U_from_D U_continuous U_nondecreasing U_initial'),
        (6, r'L(\cdot),U(\cdot)', 'L_continuous L_nondecreasing'),
        (6, r'L(0)=U(0)=0', 'L_initial'),
        (7, r'W(0)=\tilde m\cdot Z(0)=0', 'W_initial_from_parent_initial_and_projection'),
        (8, 'stationary Markov interpretation', 'stationary_substitution'),
        (9, 'nonanticipating, measurable, stationary Markov', 'minimization nonanticipation measurability stationary_feedback'),
        (9, "[-K',K']", 'K_prime'),
        (7, r'\sigma_w^2=\sum', 'q sigma_w'),
        (6, 'standard Brownian motion', 'X filtration X_initial'),
        (8, r'\tag{19}', 'D_reconstruction'), (8, r'\tag{20}', 'Z_reconstruction'),
        (8, r'\tag{22}', 'theta_reconstruction'), (8, r'\tag{23}', 'printed_constant_conflict')
    ]
    total = 0
    for page, anchor, names in groups:
        for item in names.split():
            need(ledger.get(item) == (page, anchor), 'Core model citation mismatch for '+item)
            total += 1
    return total


def verify(case, sol, size, checks):
    a, k, K, D, g, H, slope, intercept = reconstruct(case, sol, size, checks)
    model = Hamiltonian(a, k, K, D, g)
    if sol.get('feedback',{}).get('type')=='rational':
        fb=sol['feedback']
        need(fb.get('coefficient_order','ascending')=='ascending','Polynomial order')
        same(fb['domain'],[0,H],'Feedback interval')
        q=2*D
        num=list(map(rational,fb['numerator']));den=list(map(rational,fb['denominator']))
        need(len(num)==1 and len(den)==2 and den[0]>0 and den[0]+H*den[1]>0,'Rational law or pole')
        # Compare polynomials, not sample values. This proves psi=-k*q/(q+k*w)
        # throughout [0,H], with no denominator zero or clipping. Substituting
        # V'=2*a*(psi+k) gives D*V''-u*V'+a*(u+k)^2=beta+a*(u-psi)^2.
        need(num[0]*q==-k*q*den[0] and num[0]*k==-k*q*den[1],'Rational law coefficients')
        end=-k*q/(q+k*H);beta=a*k*k
        need(0<-k<=end<=K and 2*a*(end+k)==g and model.u(g)==end,'HJB boundary conditions')
        need(model.integral(beta,g,1,100)==(H,H),'Travel time')
        same(fb['range'],[-k,end],'Action range')
        shooting=sol['shooting']
        need(rational(shooting['psi_0'])==-k and rational(shooting['psi_H'])==end,'Endpoints')
        objective=sol['objective']
        need(rational(objective['value'] if isinstance(objective,dict) else objective)==beta==rational(shooting['beta']),
             'Incorrect average cost')
        checks.append(dict(test='Rational workload feedback, HJB and lift',value_exact=str(beta)))
        return
    lo, hi = verify_trace(model, H, sol['shooting'], checks)
    obj = sol['objective']
    fields(obj, {'definition': 'Unique positive beta with D*integral_0^g dy/(beta-F(y))=H', 'shooting_interval': [lo, hi], 'D': D, 'g': g}, 'objective')
    q = 2*D
    switch = model.switches[1]
    ref = sol['reference_branch']
    exact = None
    if k == 0:
        branch = 'tangent'
        need(g < 2*a*K, 'Tangent branch crosses clipping threshold')
        fields(ref, {'branch': branch, 'y': '2*sqrt(a*beta)*tan(sqrt(beta)*w/(2*sqrt(a)*D))', 'root_condition': 'y(H)=g with 0<sqrt(beta)*H/(2*sqrt(a)*D)<pi/2', 'max_action': g/(2*a), 'strict_slack': K-g/(2*a)}, 'tangent branch')
    else:
        end_u = -k*q/(q+k*H)
        if end_u <= K:
            branch = 'rational'
            exact = a*k*k
            need(lo <= exact <= hi and model.u(g) == end_u and 2*a*(end_u+k) == g, 'Closed-form endpoint or value mismatch')
            need(model.integral(exact, g, 1, 100) == (H, H), 'Exact rational travel time differs from H')
            lo = hi = exact
            fields(ref, {'branch': branch, 'psi': '-k*q/(q+k*w)', 'action_at_0': -k, 'action_at_H': end_u, 'beta_exact': exact, 'invariant_density_proportional_to': '(1+k*w/q)^2'}, 'rational branch')
        else:
            branch = 'clipped'
            need(0 <= switch < g and model.u(g) == K and lo > a*k*k, 'Clipping or separation from unconstrained value failed')
            fields(ref, {'branch': branch, 'unconstrained_action_at_H': end_u, 'K_prime': K, 'slope_at_upper_switch': switch, 'optimal_action_at_H': K}, 'clipped branch')
    fields(obj, {'rational_interval': [lo, hi], 'exact_rational_if_available': exact}, 'certified value')
    fb = sol['feedback']
    fields(fb, {'definition': 'At w invert w=D*integral_0^y ds/(beta-F(s)), then take psi(w)=clip(y/(2*a)-k,-K_prime,K_prime). F(s)=a*(u(s)+k)^2-s*u(s).', 'boundary_slopes': [0, g], 'action_range': [model.u(Q(0)), model.u(g)], 'upper_bound_binds_on_positive_length': switch < g, 'strict_action_margin': K-max(abs(model.u(Q(0))), abs(model.u(g)))}, 'feedback law')
    slopes = sorted({g*j/8 for j in range(9)} | {y for y in model.switches if 0 < y < g})
    table = fb['policy_samples']
    need(type(table) is list and len(table) == len(slopes), 'Wrong feedback sample coverage')
    previous = None
    for row, y in zip(table, slopes):
        u = model.u(y)
        fields(row, {'V_prime': y, 'optimal_action': u, 'theta': [s*u+b for s, b in zip(slope, intercept)]}, 'policy sample')
        coords = row['workload_interval']
        if y in (0, g):
            w = Q(0) if y == 0 else H
            same(coords, [w, w], 'reflection endpoint coordinate')
            wl = wh = w
        else:
            wl, wh = model.verify_integral(coords, lo, hi, y, 'time', 66, 'policy coordinate')
        need(0 <= wl <= wh <= H and (previous is None or previous < wl), 'Policy coordinates do not resolve distinct states')
        if exact is not None:
            w = q*y/(2*a*k*k-k*y)
            need(wl <= w <= wh and u == -k*q/(q+k*w), 'Exact rational policy differs from table')
        previous = wh

    inv = sol['invariant_check']
    fields(inv, {'density': 'pi(w)=1/(M*(beta-F(y(w)))); its log derivative is -psi(w)/D.', 'M_definition': 'D*integral_0^g dy/(beta-F(y))^2'}, 'invariant density')
    ml, mh = model.verify_integral(inv['normalizing_M'], lo, hi, g, 'mass', 66, 'invariant mass')
    rl, rh = model.verify_integral(inv['unnormalized_running_integral'], lo, hi, g, 'running', 66, 'invariant running cost')
    need(ml > 0, 'Stationary density lacks positive mass')
    if exact is not None:
        exact_mass = (H+k*H**2/q+k*k*H**3/(3*q*q))/exact
        exact_running = k*k*H**3/(3*q*q)
        need(ml <= exact_mass <= mh and rl <= exact_running <= rh, 'Invariant integrals differ from rational density calculation')
    def push(y):
        return [D/((hi-model.F(y))*mh), D/((lo-model.F(y))*ml)]
    lower, upper = push(Q(0)), push(g)
    avg = [rl/mh+g*upper[0], rh/ml+g*upper[1]]
    fields(inv, {'lower_push_rate': lower, 'upper_push_rate': upper, 'average_cost_interval': avg}, 'stationary pricing')
    need(min(lower+upper) > 0 and max(lo, avg[0]) <= min(hi, avg[1]), 'Endpoint fluxes or stationary value inconsistent')
    witness = a*k*k+g*D/H
    need(0 < lo <= hi < witness, 'Objective fails generated zero-policy benchmark')
    fields(sol['verification'], {'initial_W_L_U': [0, 0, 0], 'reflected_dynamics': 'Apply interval Skorokhod reflection on [0,H] to -integral psi(W) dt+sqrt(q) X_w. Continuous nondecreasing pushes start at zero. L acts only at W=0 and U only at W=H.', 'boundary_charge_cancellation': 'V_prime(0)=0 and V_prime(H)=g cancel the lower push and the charged upper push in the verification identity.', 'HJB_gap': 'a*(v+k)^2-v*y-F(y)>=0 on the full action interval, with equality at u(y). D*y_prime=beta-F(y).', 'terminal_error_per_time_bound': 'H*g/t', 'value_function_range': [0, H*g], 'witness_action': 0, 'witness_push_rate_each': D/H, 'witness_cost': witness, 'witness_finite_time_identity': '2H E[U(t)]=q*t-E[W(t)^2] at zero drift and W(0)=0'}, 'empty-start verification')
    # T is strictly decreasing from infinity to zero: F(0)=0, -K*y<=F<=0.
    # At its root the inverse coordinate satisfies D*y'=beta-F. The piecewise
    # KKT inequalities give cost >= beta*t + V(0)-E[V(W(t))] for any drift.
    # Equality holds for u(y(W)); its Lipschitz drift admits causal reflection.
    # The lower and upper pushes act only at slopes 0 and g. Bounded y also
    # makes the Brownian integral mean zero. The terminal error is <=H*g/t.
    checks.append({'test': 'Full-action HJB inequality, attaining feedback and empty-start reflection', 'branch': branch, 'smooth_slope_pieces': len(model.pieces(g)), 'boundary_derivatives': [0, g], 'verified_policy_coordinates': len(slopes), 'positive_length_upper_clipping': switch < g, 'objective_bounds': [lo, hi], 'terminal_error_times_t_at_most': H*g, 'zero_drift_witness_cost': witness})
    checks.append({'test': 'Stationary mass, integrated running cost and boundary flux pricing', 'normalizing_integral': [ml, mh], 'unnormalized_running_integral': [rl, rh], 'lower_push_rate': lower, 'upper_push_rate': upper, 'stationary_cost_bounds': avg})
    checks.append({'test': 'Core citation records matched against supplied model and review', 'matched_core_items': check_ledger(sol)})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True, type=Path)
    parser.add_argument('--solution', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    checks = []
    name = None
    passed = False
    try:
        case, size = read_json(args.instance, 1 << 20)
        need(type(case.get('instance_id')) is str and len(case['instance_id']) <= 64, 'Missing or invalid instance identifier')
        name = case['instance_id']
        sol, _ = read_json(args.solution, 8 << 20)
        if 'product_catalog' in case:
            need(sol['instance_id']==case['instance_id'] and sol['model_variant']==case['model_variant']=='original_equivalent_sku_market','SKU input identity')
            need(sol['status']==sol['workload_certificate']['status'] in ('optimal','optimal_certified'),'SKU workload status')
            verify(case['aggregate_projection'],sol['workload_certificate'],size,checks)
            from publication_check import check_sku
            if sol['workload_certificate'].get('feedback',{}).get('type')=='rational' and isinstance(sol['sku_market']['nominal_demand_by_good'][0],list):
                from publication_check import product_groups
                groups=product_groups(case);proj=case['aggregate_projection'];sku=sol['sku_market']
                rates=sku['nominal_demand_by_good'];prices=sku['posted_prices_by_good']
                need(len(rates)==len(prices)==len(groups),'SKU rows')
                need(sku['unconstrained_rate_rule']=='potential/2' and sku['class_lift']=='proportional_to_potential','SKU lift')
                util=Q(0);P=rational(proj['price_ceiling'])
                for i,(count,a,b,total,weights,base) in enumerate(groups):
                    need(len(rates[i])==len(prices[i])==count,'SKU count')
                    bar=rational(proj['derived']['lambda_bar'][i])
                    for j,(rate,price) in enumerate(zip(rates[i],prices[i])):
                        amount=rational(rate);potential=2*base*(a+j*b)/total
                        need(amount==bar*(a+j*b)/total and amount>0 and rational(price)==P*(1-amount/potential),
                             'SKU rate or inverse-demand mismatch')
                        util+=amount/rational(proj['mu'][i])
                need(util==1,'SKU capacity')
                mu=rational(proj['mu'][0]);rho=mu/rational(proj['derived']['Lambda'])
                checks.append(dict(test='Dense SKU prices and rates',checked=sum(len(row) for row in rates),
                                   capacity_multiplier_verified=rational(sku['capacity_price'])==P*(1-rho)*mu))
            else:checks.append(check_sku(case,sol))
        else:verify(case, sol, size, checks)
        passed = True
    except Exception as error:
        checks.append({'error': type(error).__name__, 'detail': str(error)[:500]})
    report = {'instance_id': name, 'passed': passed, 'checks': wire(checks), 'limitations': LIMITS}
    with args.output.open('w', encoding='utf-8') as stream:
        json.dump(report, stream, indent=2, allow_nan=False)
        stream.write('\n')
    return 0 if passed else 1


if __name__ == '__main__':
    raise SystemExit(main())
