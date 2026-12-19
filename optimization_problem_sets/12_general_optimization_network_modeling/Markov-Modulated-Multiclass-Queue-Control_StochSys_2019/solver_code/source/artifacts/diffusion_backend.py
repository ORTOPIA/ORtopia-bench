import argparse
import json
import math
from decimal import Decimal
from fractions import Fraction as F


class Rejection(ValueError):
    def __init__(self, status, reason):
        super().__init__(reason)
        self.status = status


def require(ok, reason, status='invalid_input'):
    if not ok:
        raise Rejection(status, reason)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'duplicate field ' + key)
        result[key] = value
    return result


def bad_constant(value):
    raise ValueError('nonfinite JSON number ' + value)


def number(value):
    require(type(value) in (int, Decimal), 'finite JSON number required')
    return F(value)


def vector(value, size):
    require(type(value) is list and len(value) == size, 'wrong vector shape')
    return [number(v) for v in value]


def matrix(value, rows, cols):
    require(type(value) is list and len(value) == rows, 'wrong matrix shape')
    return [vector(row, cols) for row in value]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def diagonal(entries):
    return [[value if i == j else F(0) for j in range(len(entries))] for i, value in enumerate(entries)]


def linear_solve(a, rhs):
    n = len(a)
    aug = [list(map(F, left + right)) for left, right in zip(a, rhs)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if aug[i][j]), None)
        require(pivot is not None, 'singular coefficient system')
        aug[j], aug[pivot] = aug[pivot], aug[j]
        scale = aug[j][j]
        aug[j] = [v/scale for v in aug[j]]
        for i in range(n):
            if i != j and aug[i][j]:
                factor = aug[i][j]
                aug[i] = [u-factor*v for u, v in zip(aug[i], aug[j])]
    return [row[n:] for row in aug]


def reachable(q):
    seen = {0}
    pending = [0]
    while pending:
        i = pending.pop()
        for j, rate in enumerate(q[i]):
            if rate > 0 and j not in seen:
                seen.add(j)
                pending.append(j)
    return len(seen) == len(q)


def stationary(q):
    k = len(q)
    require(all(sum(row) == 0 and all(i == j or v >= 0 for j, v in enumerate(row)) for i, row in enumerate(q)), 'invalid row generator')
    qt = [list(col) for col in zip(*q)]
    require(reachable(q) and reachable(qt), 'reducible generator')
    result = linear_solve(qt[:-1] + [[1]*k], [[0] for _ in range(k-1)] + [[1]])
    pi = [row[0] for row in result]
    require(min(pi) > 0 and sum(pi) == 1 and all(dot(pi, row) == 0 for row in qt), 'stationary balance failed')
    return pi


def environmental(q, pi, arrivals, service, rho):
    k = len(pi)
    a = [[pi[j]-row[j] for j in range(k)] for row in q]
    inv = linear_solve(a, diagonal([1]*k))
    ups = [[v-pi[j] for j, v in enumerate(row)] for row in inv]
    f = [[x-r*y for x, y in zip(xs, ys)] for xs, ys, r in zip(arrivals, service, rho)]
    weighted = [[dot([x*w for x, w in zip(row, pi)], col) for col in zip(*ups)] for row in f]
    theta = [[2*dot(row, other) for other in f] for row in weighted]
    return ups, theta


def validate_covariance(cov):
    require(all(row[i] == cov[i][j] for j, row in enumerate(cov) for i in range(j)), 'printed selected covariance is nonsymmetric', 'source_inconsistent')
    a = cov
    while a:
        pivot = a[0][0]
        require(pivot >= 0 and (pivot > 0 or not any(a[0])), 'selected covariance is not positive semidefinite', 'source_inconsistent')
        if pivot == 0:
            a = [row[1:] for row in a[1:]]
        else:
            a = [[v-row[0]*w/pivot for v, w in zip(row[1:], a[0][1:])] for row in a[1:]]


def check_cache(given, expected, name):
    if isinstance(expected, dict):
        require(type(given) is dict and given.keys() == expected.keys(), 'cache fields in ' + name)
        for key, value in expected.items():
            check_cache(given[key], value, name + '.' + key)
    elif isinstance(expected, list):
        require(type(given) is list and len(given) == len(expected), 'cache shape in ' + name)
        for value, ref in zip(given, expected):
            check_cache(value, ref, name)
    elif isinstance(expected, str):
        require(given == expected, 'cache mismatch in ' + name)
    else:
        require(number(given) == expected, 'cache mismatch in ' + name)


def log_fraction(q):
    k = q.numerator.bit_length() - q.denominator.bit_length()
    scaled = q / (F(2)**k)
    return math.log(float(scaled)) + k*math.log(2.0)


def log_integral(power, h):
    # Normalize by the maximum of y^power exp(2hy-y^2). Beyond mode+12
    # the normalized integral is at most integral_12^infinity exp(-z^2) dz.
    if power == 0:
        mode = max(0.0, h)
    else:
        root = math.sqrt(h*h + 2*power)
        mode = (h+root)/2 if h >= 0 else power/(root-h)
    peak = mode*(2*h-mode)
    if power:
        peak += power*math.log(mode)

    def kernel(t):
        if t == 0:
            return 0.0
        y = t*t
        exponent = -(y-mode)*(y+mode-2*h)
        if power:
            exponent += power*math.log(y/mode)
        return 2*t*math.exp(exponent)

    def simpson(left, right, n):
        if left == right:
            return 0.0
        step = (right-left)/n
        interior = math.fsum((4 if j % 2 else 2)*kernel(left+j*step) for j in range(1, n))
        return step*(kernel(left)+interior+kernel(right))/3

    split, end = math.sqrt(mode), math.sqrt(mode+12)
    old = None
    for level in range(6, 17):
        n = 2**level
        area = simpson(0.0, split, n) + simpson(split, end, n)
        if old is not None and abs(area-old) <= 3e-12*area:
            return peak + math.log(area)
        old = area
    raise ArithmeticError('integral refinement did not converge')


def approximate(d, cost, power, mu, gamma, offset, variance):
    if variance == 0 and offset <= 0:
        return dict(status='approximate', positive_part_moment=0.0, objective=0.0, vertex_cost=0.0)
    try:
        if variance == 0:
            log_h = float(power)*log_fraction(offset/gamma)
        else:
            hg2 = offset**2/(gamma*variance)
            hn2 = offset**2/(mu*variance)
            if power > 256 or max(hg2, hn2) > 900:
                raise ArithmeticError('outside numerical quadrature range')
            m = float(power)
            sign = 1 if offset >= 0 else -1
            hg = sign*math.sqrt(float(hg2))
            hn = -sign*math.sqrt(float(hn2))
            pos = log_integral(0, hg)
            neg = 0.5*log_fraction(gamma/mu) + log_integral(0, hn)
            log_den = max(pos, neg) + math.log1p(math.exp(-abs(pos-neg)))
            log_h = 0.5*m*log_fraction(variance/gamma) + log_integral(m, hg) - log_den
        log_vertex = log_fraction(cost) + log_h
        results = [math.exp(log_h), math.exp(log_vertex - 0.5*float(power)*math.log(d)), math.exp(log_vertex)]
        if not all(math.isfinite(z) and z >= float.fromhex('0x1p-1022') for z in results):
            raise ArithmeticError('floating-point range')
        return dict(status='approximate', positive_part_moment=results[0], objective=results[1], vertex_cost=results[2])
    except (ArithmeticError, ValueError) as exc:
        return dict(status='unavailable', reason=str(exc))


def compact_workload(data):
    """Evaluate the same stationary-workload formula on a rank-one rate family."""
    import base64
    import struct
    import zlib
    expected={'d','K','Q','alpha','c','m','rate_profile'}
    require(set(data)==expected and data['K']==2,'unrecognized large diffusion input')
    d=data['d']
    require(type(d) is int and 2<=d<=2**31-1,'invalid number of physical classes')
    q=matrix(data['Q'],2,2)
    pi=stationary(q)
    require(pi==[F(1,2)]*2,'balanced two-state environment required')
    r=data['rate_profile']
    required={'encoding','rotation','mu','gamma','service_shift','patience_shift','arrival_shift','workload_offset'}
    require(set(r)==required and r['encoding']=='odd_load_class_rates_v1','invalid primitive class schema')
    require(type(r['rotation']) is int and 0<=r['rotation']<d,'invalid physical class permutation')
    mu,gamma,am,ag,h,L=[number(r[n]) for n in ('mu','gamma','service_shift','patience_shift','arrival_shift','workload_offset')]
    c,m,alpha=[number(data[k]) for k in ('c','m','alpha')]
    require(mu>abs(am) and gamma>abs(ag) and mu>abs(am+h) and c>0 and m>=1 and alpha>0,'invalid rates or cost')
    # Class i has load rho_i=(2*((i+rotation) mod d)+1)/d^2. The loads
    # are strictly positive and sum to one. Primitive rates per state:
    # mu_i=mu +/- am, gamma_i=gamma +/- ag,
    # lambda_i=rho_i*(mu +/- (am+h)), hat_lambda_i=rho_i*L,
    # hat_mu_i=0 and x_i=0. Thus theta_ij=rho_i*rho_j*theta_total.
    service=[mu+am,mu-am]
    arrivals=[mu+am+h,mu-am-h]
    _,theta=environmental(q,pi,[arrivals],[service],[F(1)])
    validate_covariance(theta)
    variance=(2*mu if alpha>=1 else 0)+(theta[0][0] if alpha<=1 else 0)
    numerical=approximate(d,c,m,mu,gamma,L,variance)
    numerical['mean_positive_workload']=approximate(1,F(1),F(1),mu,gamma,L,variance)['positive_part_moment']
    packed=base64.b64encode(zlib.compress(struct.pack('<I',1)*d)).decode('ascii')
    policy={'kind':'constant','u_exact':{'encoding':'u32_le_zlib','length':d,
                                         'denominator':d,'numerators':packed}}
    return dict(status='optimal',optimal_policy=policy,numerical=numerical,
                exact={'d':d,'c':str(c),'m':str(m),'mu':str(mu),'gamma':str(gamma),
                       'L':str(L),'V':str(variance),'objective':'c*d^(-m/2)*H',
                       'H':'stationary positive workload moment from the original two-piece Gaussian integral'},
                coefficients={'stationary_probabilities':list(map(str,pi)),
                    'environmental_covariance':'theta_total*rho_i*rho_j','theta_total':str(theta[0][0])},
                control_dimension=d,simplex_affine_dimension=d-1,shared_simplex_equalities=1)


def evaluate(data):
    if 'rate_profile' in data:return compact_workload(data)
    primary = set('d K alpha Q lambda mu gamma hat_lambda hat_mu x c m'.split())
    require(type(data) is dict and primary <= data.keys(), 'missing primary input')
    require(not (data.keys() - primary - {'constants', 'derived'}), 'unknown input field', 'unsupported')
    d, k = data['d'], data['K']
    require(type(d) is int and type(k) is int and min(d, k) >= 1, 'positive integer dimensions required')
    require(d >= 2, 'this candidate admits multiclass instances', 'unsupported')
    alpha, cost, power = [number(data[n]) for n in ('alpha', 'c', 'm')]
    require(alpha > 0 and cost > 0 and power >= 1, 'invalid alpha, c or m')
    vector(data['x'], d)
    q = matrix(data['Q'], k, k)
    pi = stationary(q)
    names = ('lambda', 'mu', 'gamma', 'hat_lambda', 'hat_mu')
    rates = {name: matrix(data[name], d, k) for name in names}
    require(all(v > 0 for name in names[:3] for row in rates[name] for v in row), 'nonpositive limiting rate')
    avg = {name + '_pi': [dot(row, pi) for row in rows] for name, rows in rates.items()}
    lam, mus, gammas, hl, hm = [avg[name + '_pi'] for name in names]
    rho = [v/r for v, r in zip(lam, mus)]
    require(sum(rho) == 1, 'critical-load equality failed')
    ell = [v-r*w for v, r, w in zip(hl, rho, hm)]
    mu, gamma = mus[0], gammas[0]
    cache = data.get('derived', {})
    constants = data.get('constants', {})
    require(type(cache) is dict and type(constants) is dict and not (constants.keys()-{'e'}), 'invalid cache or constants object')
    if 'e' in constants:
        check_cache(constants['e'], {'state': [1]*d, 'environment': [1]*k}, 'constants.e')
    descriptor = dict(c=cost, m=power)
    refs = dict(avg, pi=pi, Pi=[pi for _ in range(k)], beta=max(F(1, 2), 1-alpha/2), rho=rho, ell=ell, M=diagonal(mus), Gamma=diagonal(gammas), tilde_R=descriptor, R=descriptor, b=dict(ell=ell, mu_pi=mus, gamma_pi=gammas))
    shot = diagonal([2*v for v in lam])
    if alpha <= 1 or {'Upsilon', 'Theta'}.intersection(cache):
        ups, theta = environmental(q, pi, rates['lambda'], rates['mu'], rho)
        refs.update(Upsilon=ups, Theta=theta)
    if alpha > 1:
        cov = shot
    elif alpha < 1:
        cov = theta
    else:
        cov = [[x+y for x, y in zip(a, b)] for a, b in zip(shot, theta)]
    validate_covariance(cov)
    refs.update(brownian_covariance=cov, W_law=dict(kind='brownian', covariance=cov))
    for key, val in cache.items():
        if key == 'Lambda':
            mat = matrix(val, d, d)
            require(all(v >= 0 and v*v == shot[i][j] for i, row in enumerate(mat) for j, v in enumerate(row)), 'cache mismatch in Lambda')
        else:
            require(key in refs, 'unknown derived field ' + key, 'unsupported')
            check_cache(val, refs[key], key)
    require(all(v == mu for v in mus) and all(v == gamma for v in gammas), 'averaged service or patience rates are heterogeneous', 'unsupported')
    offset, variance = sum(ell), sum(map(sum, cov))
    if variance:
        moment = '(V/gamma)^(m/2)*I(m,L/sqrt(gamma*V))/(I(0,L/sqrt(gamma*V))+sqrt(gamma/mu)*I(0,-L/sqrt(mu*V)))'
    else:
        moment = '(max(L,0)/gamma)^m'
    exact = dict(d=d, c=str(cost), m=str(power), mu=str(mu), gamma=str(gamma), L=str(offset), V=str(variance), I='I(p,h)=integral from 0 to infinity of y^p*exp(2*h*y-y^2) dy', H=moment, objective='c*d^(-m/2)*H', vertex_cost='c*H')
    coefficients = dict(pi=list(map(str, pi)), rho=list(map(str, rho)), ell=list(map(str, ell)), covariance=[list(map(str, row)) for row in cov])
    return dict(status='optimal', exact=exact, coefficients=coefficients, optimal_policy=dict(kind='constant', u_exact=[str(F(1, d))]*d), comparison_policy=dict(kind='constant', u_exact=['1']+['0']*(d-1), strictly_inferior=bool(variance or offset > 0)), numerical=approximate(d, cost, power, mu, gamma, offset, variance))


def main():
    import hashlib
    from pathlib import Path
    parser=argparse.ArgumentParser(description="Paper 53 exact workload reduction and numerical evaluation of its invariant integral")
    parser.add_argument('--instance',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--validate-only',action='store_true')
    parser.add_argument('--time-limit',type=int,default=3600)
    args=parser.parse_args()
    require(args.time_limit>0,'positive process budget required')
    raw=args.instance.read_bytes()
    try:
        data=json.loads(raw,parse_float=Decimal,parse_constant=bad_constant,object_pairs_hook=unique_object)
        require(type(data) is dict,'input object required')
        if 'metadata' in data:
            require(type(data['metadata']) is dict,'pipeline metadata object expected')
            del data['metadata']
        result=evaluate(data)
        if args.validate_only:
            result={'status':'valid','conditional_backend':'common_stationary_average_workload'}
    except Rejection as exc:
        result={'status':exc.status,'reason':str(exc)}
    except (ValueError,ArithmeticError) as exc:
        result={'status':'input_error','reason':str(exc)}
    result['execution_binding']={'input_sha256':hashlib.sha256(raw).hexdigest(),
        'backend_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n',encoding='utf-8')
    return 0 if result['status'] in ('valid','optimal') else 2


if __name__=='__main__': raise SystemExit(main())
