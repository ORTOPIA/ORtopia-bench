import argparse
import json
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING, getcontext
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from random import Random


MODEL = '47fd9af48a0eea73ae5f3ecc4cfae3f59d6cb2f2b90ed136ef970ed3b50380a3'
FORMAT = 'P2-reciprocal-normal-tail-v1'
PREC = 112
getcontext().prec = PREC
DOWN = Context(prec=PREC, rounding=ROUND_FLOOR)
UP = Context(prec=PREC, rounding=ROUND_CEILING)
TOL = D('1e-60')
ZERO, ONE = D(0), D(1)
HALF = D('0.5')


def need(ok, message):
    if not ok:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, val in pairs:
        need(key not in result, 'duplicate JSON key ' + key)
        result[key] = val
    return result


def bad_constant(token):
    raise ValueError('nonfinite JSON number ' + token)


def read_json(path):
    with path.open('r', encoding='utf-8') as stream:
        return json.load(stream, object_pairs_hook=unique_object, parse_constant=bad_constant)


class I:
    # Decimal interval endpoints. Arithmetic uses explicit rounding directions.
    def __init__(self, lo, hi=None):
        self.lo = D(lo)
        self.hi = self.lo if hi is None else D(hi)
        need(self.lo.is_finite() and self.hi.is_finite() and self.lo <= self.hi, 'invalid interval')

    def __neg__(self):
        return I(self.hi.copy_negate(), self.lo.copy_negate())

    def __add__(self, other):
        other = iv(other)
        return I(DOWN.add(self.lo, other.lo), UP.add(self.hi, other.hi))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-iv(other))

    def __rsub__(self, other):
        return iv(other) + (-self)

    def __mul__(self, other):
        other = iv(other)
        pairs = [(a, b) for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return I(min(DOWN.multiply(a, b) for a, b in pairs), max(UP.multiply(a, b) for a, b in pairs))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = iv(other)
        need(other.lo > 0 or other.hi < 0, 'division through zero')
        return self * I(DOWN.divide(ONE, other.hi), UP.divide(ONE, other.lo))

    def __rtruediv__(self, other):
        return iv(other) / self

    def __pow__(self, n):
        need(isinstance(n, int) and n >= 0, 'unsupported power')
        result = I(1)
        for _ in range(n):
            result = result * self
        return result

    def sqrt(self):
        need(self.lo >= 0, 'negative square root')
        a, b = DOWN.sqrt(self.lo), UP.sqrt(self.hi)
        # Decimal sqrt is correctly rounded to nearest. Preserve exact squares.
        if Q(a)**2 > Q(self.lo):
            a = DOWN.next_minus(a)
        if Q(b)**2 < Q(self.hi):
            b = UP.next_plus(b)
        return I(a, b)

    def width(self):
        return UP.subtract(self.hi, self.lo)

    def mag(self):
        return max(self.lo.copy_abs(), self.hi.copy_abs())

    def show(self):
        low = Context(prec=26, rounding=ROUND_FLOOR).plus(self.lo)
        high = Context(prec=26, rounding=ROUND_CEILING).plus(self.hi)
        return [str(low), str(high)]


def iv(x):
    if isinstance(x, I):
        return x
    if isinstance(x, Q):
        n, d = D(x.numerator), D(x.denominator)
        return I(DOWN.divide(n, d), UP.divide(n, d))
    return I(x)


def overlap(a, b):
    return I(max(a.lo, b.lo), min(a.hi, b.hi))


def contains(box, x):
    x = iv(x)
    return box.lo <= x.lo and x.hi <= box.hi


def zero_check(x, name):
    need(contains(x, 0) and x.width() < D('1e-45'), name + ' residual ' + str(x.show()))


def atan_unit(n):
    # Even number of alternating terms gives a lower bound.
    count = 210
    a = sum((Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(count)), Q(0))
    b = a + Q(1, (2*count+1)*n**(2*count+1))
    return I(iv(a).lo, iv(b).hi)


# atan(1/2)+atan(1/3)=pi/4 by the tangent addition identity.
PHI0 = 1 / (8 * (atan_unit(2) + atan_unit(3))).sqrt()


@lru_cache(maxsize=4096)
def normal_point(x):
    need(x >= 0, 'normal argument must be nonnegative')
    if x == 0:
        return I(HALF), PHI0
    if x >= 20:
        # phi(x)<exp(-200)<10^-85 and the survival probability is <phi(x)/x.
        eps = D('1e-85')
        return I(DOWN.subtract(ONE, eps), ONE), I(0, eps)
    square = I(x)*x
    arg = -square/2
    # Decimal.exp is correctly rounded. Adjacent values enclose its exact result.
    density = PHI0 * I(DOWN.next_minus(DOWN.exp(arg.lo)), UP.next_plus(UP.exp(arg.hi)))
    # Integral of the normal density from 0 to x equals x*phi(x)*sum a_n.
    # a_0=1, a_(n+1)/a_n=x^2/(2n+3), from the integrating-factor ODE.
    lower = upper = term_l = term_u = ONE
    n = 0
    while True:
        denom = D(2*n+3)
        term_l = DOWN.divide(DOWN.multiply(term_l, square.lo), denom)
        term_u = UP.divide(UP.multiply(term_u, square.hi), denom)
        if square.hi*2 < denom and term_u <= DOWN.multiply(upper, D('1e-99')):
            upper = UP.add(upper, UP.multiply(D(2), term_u))
            break
        lower = DOWN.add(lower, term_l)
        upper = UP.add(upper, term_u)
        n += 1
    prob = HALF + x*density*I(lower, upper)
    return overlap(prob, I(HALF, ONE)), density


def normal(x):
    x = iv(x)
    pl, dl = normal_point(x.lo)
    ph, dh = normal_point(x.hi)
    return I(pl.lo, ph.hi), I(dh.lo, dl.hi)


def keys(obj, names, label):
    need(isinstance(obj, dict) and set(obj) == set(names), label + ' fields differ')


def exact_string(s):
    need(isinstance(s, str) and 0 < len(s) <= 300, 'invalid exact rational')
    parts = s.split('/')
    need(len(parts) in (1, 2) and all(p.removeprefix('-').isascii() and p.removeprefix('-').isdigit() for p in parts), 'invalid rational syntax')
    return Q(s)


def display(s):
    need(isinstance(s, list) and len(s) == 2, 'expected two decimal bounds')
    for item in s:
        need(isinstance(item, str) and len(item) <= 160, 'invalid decimal bound')
        p = item.removeprefix('-').split('.')
        need(len(p) == 2 and len(p[1]) == 20 and all(v.isascii() and v.isdigit() for v in p), 'expected a 20-place enclosure')
    return I(s[0], s[1])


class Claims:
    def __init__(self):
        self.count = 0
        self.max_width = ZERO

    def box(self, name, submitted, independent):
        v = display(submitted)
        need(contains(v, independent), name + ' fails containment, computed ' + str(independent.show()))
        self.count += 1
        self.max_width = max(self.max_width, v.width())
        return v


def parameter(s, e, k, r):
    return {'mu_theta': '10', 'sigma_theta': str(s), 'sigma_epsilon': str(e), 'information_cost': {'family': 'reciprocal', 'k': k}, 'operations_costs': {'family': 'normal_tail_inverse', 'rho': r}}


CONVENTIONS = {
    'numbers': 'Parameter strings are exact decimals. S=sigma_theta and e=sigma_epsilon are standard deviations.',
    'normal_tail_inverse': 'R=rho, p=Phi(-R), T=R/phi(R), v=0, c=T*(1-p), c_prime=T, sales_price=1+c.',
    'reciprocal': 'Gamma(w)=k*(1/w-1), 0<w<=1.',
    'primitives': 'theta~N(m,S^2), epsilon~N(0,e^2), eta~N(0,sigma_eta^2), independent. Signal s=theta+eta. Demand X=theta+a+epsilon. w^2=sigma_eta^2/(sigma_eta^2+S^2).',
    'posterior': 'M_w~N(m,S^2*(1-w^2)), M_1=m. Conditional theta variance S^2*w^2. At an interior w, M_w=w^2*m+(1-w^2)*s.',
    'contract': 'Producer offers alpha(r)>=0 and signed beta(r) for every r in R. Compensation alpha(r)*X+beta(r). Seller chooses acquisition, report and effort a>=0 with cost a^2/2.',
    'constraints': 'Global truthful IC1 for all real types and reports. Global fixed-menu IC2 on (0,1]. Ex ante IR at reservation zero, with commitment after acceptance.',
    'objective': 'm+E[alpha-alpha^2/2]-Gamma(w)-rho*sqrt(S^2*w^2+e^2)-seller_net(w), with seller_net(w)=E[U(M_w)]-Gamma(w). Production is optimized out.'}


def shard(instance):
    labels = [f'{tier}_{i:02d}' for tier, size in [('small',3), ('medium',4), ('large',3)] for i in range(1, size+1)]
    j = labels.index(instance['instance_id'])
    seed = instance['metadata']['seed']
    need(type(seed) is int, 'seed must be an integer')
    levels = [str(D(i).scaleb(-1)) for i in range(1, 30, 2)]
    grid = [{'parameter_id': f'p18_S{s}_k{k}_rho{r}', 'parameters': parameter(s, 0, k, r)} for s in (1, 2, 3) for k in levels for r in levels]
    Random(seed).shuffle(grid)
    fixed = [parameter(*p) for p in [(3,0,'0.2','0.2'), (1,0,'2.9','0.1'), (3,0,'0.2','0.8'), (1,1,'0.1','0.5'), (1,0,'0.5','0.75'), (3,0,'0.1','2.9')]]
    primary = fixed + [row['parameters'] for row in grid if row['parameters'] not in fixed][:4]
    rows = grid[j::10]
    if 'free_endpoint_menu' in instance:
        from publication_check import FREE_ENDPOINT_SIZES, free_endpoint_spec, free_endpoint_witness
        need(3<=j<7 and 'paid_report_intervals' not in instance, 'free endpoint menus are a separate medium family')
        need(instance['free_endpoint_menu']==free_endpoint_spec(FREE_ENDPOINT_SIZES[j-3]), 'free menu domain differs')
        primary[j]=next(row['parameters'] for row in rows if free_endpoint_witness(row['parameters'])<=0)
    if 'paid_report_intervals' in instance:
        need(j>=7 and instance['paid_report_intervals'] in (500009+109*(j-6),1000009+109*(j-6)),'invalid sized primary menu')
        primary[j]=next(row['parameters'] for row in rows if row['parameters']['sigma_theta']=='3' and Q(row['parameters']['information_cost']['k'])<Q(8,5) and Q(row['parameters']['operations_costs']['rho'])>=Q(3,2))
    need(instance['parameters'] == primary[j], 'primary differs from the seeded design')
    need(instance['page_18'] == rows, 'study shard differs in membership, order, ID or parameters')
    need(instance['conventions'] == CONVENTIONS, 'model conventions differ')
    origins = ['page 14', 'page 18', 'page 14', 'review positive-noise calibration', 'derived reciprocal-cost calibration']
    expected_origin='page 18' if 'free_endpoint_menu' in instance else (origins[j] if j < len(origins) else 'page 18')
    need(instance['metadata']['primary_source'] == expected_origin, 'primary source label differs')
    return rows


COMMON = {'type_report_domain':'x,r in R', 'report_given_type_x':'x', 'effort_given_report_r':'alpha(r)', 'wage_given_sales_X_and_report_r':'alpha(r)*X+beta(r)', 'production_derived_at_truth':'x+alpha(x)-R*D(t)', 'participation':'weakly individually rational at acceptance'}
DEFS = {'D(t)':'sqrt(S^2*t^2+e^2)', 'd(t)':'S*sqrt(1-t^2)', 'L':'k*sqrt(1-t^2)/(S*t^3)', 'lambda':'unique positive root of lambda*Phi(1/lambda)=L', 'F':'Phi(1/lambda)', 'b':'lambda/d(t)', 'h':'m-1/b', 'J':'(1+lambda^2)*F+lambda*phi(1/lambda)', 'K':'Gamma(t)-J/(2*b)', 'G(t)':'F+lambda*phi(1/lambda)-J/2'}
HINGE = {**COMMON, 't':'unique t in (0,1) with R*S^2*t/D(t)-k/t^2-(k/S)^2*(3-2*t^2)/(t^7*F)=0', 'definitions':DEFS, 'alpha(r)':'b*max(0,r-h)', 'U(x)':'b*max(0,x-h)^2/2+K', 'beta(r)':'U(r)-r*alpha(r)-alpha(r)^2/2', 'signal_noise_variance':'S^2*t^2/(1-t^2)'}


def costs(r, cert, claims):
    cdf, density = normal(r)
    p = 1-cdf
    total = r/density
    c, gap = total*cdf, total*p
    need(c.lo > 0 and 0 < gap.lo <= gap.hi < 1, 'primitive cost order fails')
    op = cert['operations']
    need(exact_string(op['v']) == 0 and exact_string(op['rho_forward_exact']) == Q(r.lo) and exact_string(op['fractile_normal_quantile_exact']) == -Q(r.lo), 'exact cost primitive mismatch')
    for name, val in [('c',c), ('c_prime',total), ('sales_price',1+c), ('c_prime_minus_c',gap), ('fractile',p)]:
        claims.box(name, op[name], val)
    # Standardized expected positive parts at z=-R and the production FOC.
    zero_check(c*p-gap*cdf, 'production fractile')
    loss = c*(density-r*p) + gap*(density+r*cdf)
    zero_check(loss-r, 'expected two-sided loss per unit conditional SD')
    return gap, loss


def quantities(t, s, e, k, r):
    spread = s*(1-t**2).sqrt()
    demand = ((s*t)**2+e**2).sqrt()
    moment = k*spread/(s**2*t**3)
    a = r*s**2*t/demand-k/t**2
    b = (k/s)**2*(3-2*t**2)/t**7
    return spread, demand, moment, a, b


def precision(s, e, k, r):
    def sign(x):
        _, _, moment, a, b = quantities(I(x), s, e, k, r)
        # F is strictly between 1/2 and 1 at an interior point.
        if (a-b).hi <= 0:
            return -1
        if (a-2*b).lo >= 0:
            return 1
        y = b/a
        residual = normal(y/moment)[0]-y
        return 1 if residual.lo > 0 else -1 if residual.hi < 0 else 0

    lo, hi = ZERO, ONE
    while hi-lo > TOL:
        mid = (lo+hi)/2
        side = sign(mid)
        if side < 0:
            lo = mid
        elif side > 0:
            hi = mid
        else:
            left, right = max(lo, mid-TOL/4), min(hi, mid+TOL/4)
            need((left == lo or sign(left) < 0) and (right == hi or sign(right) > 0), 'cannot isolate precision at requested resolution')
            lo, hi = left, right
            break
    return I(lo, hi)


def trial_multiplier(moment):
    lo, hi = moment.lo, (2*moment).hi
    while hi-lo > TOL:
        mid = (lo+hi)/2
        residual = mid*normal(1/I(mid))[0]-moment
        if residual.hi < 0:
            lo = mid
        elif residual.lo > 0:
            hi = mid
        else:
            # d(lambda Phi(1/lambda))/d lambda >= 1/2.
            err = UP.multiply(D(2), residual.mag())
            return overlap(I(lo, hi), I(DOWN.subtract(mid, err), UP.add(mid, err)))
    return I(lo, hi)


def integrals(lam):
    # Integrate 1, Z and Z^2 over Z >= -1/lambda by integration by parts.
    u = 1/lam
    n0, n1 = normal(u)
    n2 = n0-u*n1
    mean = n0+lam*n1
    square = n0+2*lam*n1+lam**2*n2
    moment = n1+lam*n2
    return n0, mean, square, moment


def fixed_net(w, delta, slope, offset, s, k):
    # delta=m-h remains fixed, including at deviating precisions.
    if w.lo == w.hi == 1:
        gross = slope*delta**2/2
    else:
        d = s*(1-w**2).sqrt()
        f, pdf = normal(delta/d)
        gross = slope*((delta**2+d**2)*f+delta*d*pdf)/2
    return gross+offset-k*(1/w-1)


def review_trial(cert, claims, t, value, m, s, e, k, r):
    q0 = exact_string(cert['trial_precision_exact'])
    need(0 < q0 < 1, 'trial outside open interval')
    q = iv(q0)
    _, demand, moment, a, b = quantities(q, s, e, k, r)
    lam = trial_multiplier(moment)
    prob, mean, square, actual_moment = integrals(lam)
    zero_check(actual_moment-moment, 'trial moment')
    derivative = a-b/prob
    feasible = m+mean-square/2-k*(1/q-1)-r*demand
    db = claims.box('trial derivative', cert['trial_derivative_C'], derivative)
    claims.box('trial attainable value', cert['trial_attainable_value'], feasible)
    radius = display(cert['root_error_bound_from_trial'])
    gain = display(cert['gain_bound_over_trial'])
    need(radius.lo >= 0 and gain.lo >= 0, 'negative error bound')
    # Both fields enclose estimates made with a common derivative bound B.
    # Intersect the implied restrictions B/(2k) and B^2/(4k) exactly.
    kk = Q(k.lo)
    lower = max(Q(derivative.mag()), 2*kk*Q(radius.lo), Q(db.mag())-Q(1,10**20))
    upper = min(Q(db.mag()), 2*kk*Q(radius.hi))
    need(lower <= upper and lower**2 <= 4*kk*Q(gain.hi) and upper**2 >= 4*kk*Q(gain.lo), 'inconsistent derivative, radius and gain certificates')
    need((t-q).mag() <= radius.hi and (value-feasible).hi <= gain.hi, 'observed root distance or value gain exceeds bound')
    return {'precision':str(q0), 'cost_derivative':derivative.show(), 'feasible_value':feasible.show(), 'distance_bound':str(radius.hi), 'gain_bound':str(gain.hi)}


def review(label, par, sol):
    need(sol['parameters'] == par, 'solution parameters differ')
    m, s, e = (I(par[key]) for key in ('mu_theta','sigma_theta','sigma_epsilon'))
    k, r = I(par['information_cost']['k']), I(par['operations_costs']['rho'])
    cert, actions, objective = sol['certificate'], sol['actions'], sol['objective']
    claims = Claims()
    cost_gap, unit_loss = costs(r, cert, claims)
    mm, ss, ee, kk, rr = (Q(x.lo) for x in (m,s,e,k,r))
    witness = (rr*ss**2)**2-(kk+(kk/ss)**2)**2*(ss**2+ee**2)
    need(exact_string(cert['endpoint_derivative_sign_witness_exact']) == witness, 'endpoint sign witness differs')
    need(exact_string(cert['first_best_upper_bound']) == mm+Q(1,2)-rr*ee, 'coarse producer bound differs')
    part = cert['participation']
    need(part == {'seller_net_at_induced_precision_exact':'0', 'scope':'ex ante'}, 'participation claim differs')
    end_value = m+HALF-r*(s**2+e**2).sqrt()
    claims.box('constant-menu value', cert['constant_menu_value'], end_value)
    report = {'setting':label, 'endpoint_sign_witness':str(witness), 'emergency_cost_premium':cost_gap.show(), 'minimum_loss_per_conditional_sd':unit_loss.show()}
    if witness <= 0:
        expected = {**COMMON, 't':'1', 'alpha(r)':'1', 'beta(r)':str(-mm-Q(1,2)), 'U(x)':'x-m', 'posterior_mean':str(mm), 'signal':'no-information limit at included endpoint'}
        need(actions == expected and sol['status'] == 'globally_optimal_endpoint', 'endpoint menu, response or status differs')
        need(objective['exact'] == 'm+1/2-R*sqrt(S^2+e^2)', 'endpoint objective expression differs')
        # M_1=m. For any report optimized utility is x-m. At every w
        # its expectation is zero, hence seller net is -Gamma(w).
        net = m+1+iv(exact_string(actions['beta(r)']))-HALF
        zero_check(net, 'point-mass participation')
        # All feasible outcomes are bounded by the strongly convex outer
        # cost, whose left derivative at 1 is nonpositive. Constant effort
        # realizes the pointwise bound alpha-alpha^2/2 <= 1/2 there.
        value = end_value-net
        claims.box('global objective', objective['global_value_enclosure'], value)
        report.update({'regime':'endpoint', 'precision':['1','1'], 'seller_net':net.show(), 'net_at_half_precision':(-k).show(), 'primal_and_global_bound':value.show()})
    else:
        symbols = dict(actions)
        co = symbols.pop('coefficient_enclosures')
        need(symbols == HINGE and sol['status'] == 'globally_optimal_exact_implicit', 'interior menu, response or status differs')
        need(objective['exact'] == 'm+G(t)-Gamma(t)-R*D(t) at the unique root specified in actions', 'interior objective expression differs')
        t = precision(s,e,k,r)
        need(0 < t.lo <= t.hi < 1, 'failed to bracket an interior optimum')
        d, demand, L, a, bterm = quantities(t,s,e,k,r)
        f = overlap(bterm/a, I(HALF, ONE))
        lam = L/f
        prob, mean, second, moment = integrals(lam)
        zero_check(moment-L, 'relaxation moment')
        zero_check(a-bterm/prob, 'global outer derivative')
        slope = lam/d
        threshold = m-1/slope
        delta = m-threshold
        gamma = k*(1/t-1)
        offset = gamma-second/(2*slope)
        need(slope.lo > 0 and delta.lo > 0, 'clipped utility fails convexity or fixed-menu curvature premise')
        # U is C^1 with nonnegative, nondecreasing derivative alpha.
        # The checked beta makes each optimized report payoff its tangent.
        # Thus U(x) dominates it on the whole real line, including the pool.
        keys(co, ('t','lambda','b','h','K'), 'menu enclosure')
        for name, x in [('t',t), ('lambda',lam), ('b',slope), ('h',threshold), ('K',offset)]:
            claims.box(name, co[name], x)
        moments = cert['optimal_moments']
        keys(moments, ('L','F','E_alpha','E_alpha_squared'), 'moments')
        for name, x in [('L',L), ('F',prob), ('E_alpha',mean), ('E_alpha_squared',second)]:
            claims.box(name, moments[name], x)
        eta_var = s**2*t**2/(1-t**2)
        zero_check(eta_var/(eta_var+s**2)-t**2, 'signal variance ratio')
        zero_check(d**2+s**2*t**2-s**2, 'posterior variance decomposition')
        net = fixed_net(t,delta,slope,offset,s,k)
        zero_check(net, 'ex ante participation')
        fixed_f = normal(delta/d)[0]
        zero_check(k/t**2-slope*s**2*t*fixed_f, 'fixed-menu acquisition derivative')
        # With delta>0 the CDF increases with w. Differentiating this
        # fixed-menu derivative gives W'' <= -2k, and W is continuous at 1.
        # Check actual deviations as additional witnesses to the same menu.
        losses = []
        for w in (t/2, (t+1)/2, I(1)):
            loss = net-fixed_net(w,delta,slope,offset,s,k)
            need((loss-k*(w-t)**2).lo >= 0, 'fixed-menu deviation loss below curvature bound')
            losses.append(loss.show())
        # Direct objective: expected wage = E[U] + E[alpha^2]/2.
        wage = net+gamma+second/2
        primal = m+mean-wage-unit_loss*demand
        # Relax alpha>=0 with the IC2 moment E[Z alpha]=L. The pointwise
        # supremum of (1+lambda Z)*alpha-alpha^2/2 is the clipped square/2.
        # For convex truthful utilities the interior IC2 derivative exists:
        # finite IC2 expectations at a larger variance dominate local secants.
        # dH/d(L^2)=1/(2F) is positive and increases with L^2. L^2 is
        # convex in t, D(t) convex and Gamma''>=2k. The isolated root
        # therefore bounds even competing menus inducing other precisions.
        dual = m+second/2-lam*L-gamma-r*demand
        zero_check(dual-primal, 'feasible menu versus global dual value')
        value = I(primal.lo, dual.hi)
        claims.box('global objective', objective['global_value_enclosure'], value)
        need(value.hi >= end_value.lo and Q(value.lo) <= mm+Q(1,2)-rr*ee, 'independent basic bounds inconsistent')
        trial = review_trial(cert,claims,t,value,m,s,e,k,r)
        report.update({'regime':'interior', 'precision':t.show(), 'multiplier':lam.show(), 'posterior_mean_sd':d.show(), 'signal_noise_variance':eta_var.show(), 'seller_net':net.show(), 'fixed_menu_losses_at_t_over_2_midpoint_to_1_and_1':losses, 'expected_wage':wage.show(), 'primal_lower_and_dual_upper':value.show(), 'primal_dual_gap_upper':str(UP.subtract(dual.hi,primal.lo)), 'trial':trial})
    report['verified_numeric_enclosures'] = claims.count
    report['largest_width_among_those_enclosures'] = str(claims.max_width)
    return report


def main():
    parser = argparse.ArgumentParser()
    for flag in ('--instance','--solution','--output'):
        parser.add_argument(flag, required=True, type=Path)
    args = parser.parse_args()
    result = {'instance_id':None, 'passed':False, 'checks':[], 'limitations':['Each invocation verifies the primary and the supplied seeded shard. Complete observed study coverage requires all ten reports for one seed.', 'The proof uses the reciprocal-cost Gaussian family, finite feasible induced outcomes and truthful reporting. At precision 1 the posterior mean is a point mass.', 'The cost triple is a representative. Historical primitive identity and provenance are outside this check. Descriptive certificate prose is not used as evidence.']}
    location = 'instance'
    try:
        data = read_json(args.instance)
        result['instance_id'] = data['instance_id']
        need(data['format'] == FORMAT and data['mathematical_model_sha256'] == MODEL, 'instance model mismatch')
        rows = shard(data)
        location = 'solution'
        sol = read_json(args.solution)
        need(sol['instance_id'] == data['instance_id'] and sol['mathematical_model_sha256'] == MODEL, 'solution binding mismatch')
        other = sol['page_18']
        need(isinstance(other,list) and len(other) == len(rows), 'solution study-row count differs')
        result['checks'].append({'seed':data['metadata']['seed'], 'shard_rows':len(rows), 'distinct_study_ids':len({row['parameter_id'] for row in rows}), 'primary_parameters':data['parameters'], 'menu_functions':2, 'type_report_domain':'R x R', 'precision_domain':'(0,1]', 'study_design_size':675})
        location = 'primary'
        if 'free_endpoint_menu' in data:
            from publication_check import verify_free_endpoint_menu
            result['checks'].append(verify_free_endpoint_menu(data,sol))
        else:
            result['checks'].append(review(location,data['parameters'],sol))
        if 'paid_report_intervals' in data:
            from publication_check import verify_menu
            need(sol['status']=='globally_optimal_exact_implicit','interior policy required')
            result['checks'].append(verify_menu(data['paid_report_intervals'],sol['paid_menu']))
        for row, claimed in zip(rows,other):
            location = row['parameter_id']
            need(claimed['parameter_id'] == location, 'solution study ID or order differs')
            result['checks'].append(review(location,row['parameters'],claimed))
        result['passed'] = True
    except Exception as exc:
        result['checks'].append({'location':location, 'error':type(exc).__name__ + ': ' + str(exc)})
    with args.output.open('w', encoding='utf-8') as stream:
        json.dump(result,stream,indent=2,allow_nan=False)
        stream.write('\n')
    return 0 if result['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())