from fractions import Fraction
from math import isqrt, nextafter, inf


def _edge(q, up):
    q = Fraction(q)
    f = float(q)
    if up and Fraction(f) < q:
        return nextafter(f, inf)
    if not up and Fraction(f) > q:
        return nextafter(f, -inf)
    return f


def _id_parts(instance_id):
    s = str(instance_id).strip().lower()
    if not s or len(s) > 128:
        raise ValueError('instance ID')
    if s.startswith('-') and s[1:].isascii() and s[1:].isdigit():
        raise ValueError('numeric ordinal')
    digits = '0123456789'
    end = len(s)
    while end and s[end-1] not in digits:
        end -= 1
    start = end
    while start and s[start-1] in digits:
        start -= 1
    ordinal = int(s[start:end]) if end else 1
    prefix = s[:start].rstrip(' -_') if end else s
    for tier, name in enumerate(('small', 'medium', 'large')):
        if name in s or prefix == name[0]:
            if not 1 <= ordinal <= 65536:
                raise ValueError('tier ordinal')
            return tier, ordinal - 1
    if not end or not 1 <= ordinal <= 196608:
        raise ValueError('numeric ordinal')
    return (ordinal-1) % 3, (ordinal-1) // 3


def make_instance(instance_id, seed):
    tier, index = _id_parts(instance_id)
    n = (100, 1000, 10000)[tier]
    salt = int(seed) % 256
    base = (5, 10, 6, 9, 7, 8)[(index + salt) % 6]
    variant = 256 * index + salt
    stock = n * base
    off = {'kind': 'finite', 'value': 20} if (index + salt) % 2 == 0 else {'kind': 'positive_infinity'}
    p = {
        'initial_inventory': stock, 'selling_horizon': 1,
        'price_lower': 5, 'price_upper': 10, 'shutoff_price': off,
        'demand_rate_bound': 19*n, 'demand_slope_lower': n/4,
        'demand_slope_upper': 9*n/8,
        'minimum_peak_revenue_rate': n*(32 + variant/16777216),
        'poisson_process': {'family': 'poisson', 'rate': 1}
    }
    c = {
        'base_data': {'n': n, 'normalized_stock': base, 'variant': variant, 'normalized_rate_bound': 19, 'normalized_slope_bounds': [0.25, 1.125], 'normalized_peak_floor': 32 + variant/16777216},
        'provenance': 'Section 6.3 price interval, horizon, market sizes and positive-part linear form. The specific class thresholds, stock variants and pair of curves are deterministic experimental data.',
        'curve_formula': 'lambda(p)=max(0,A-B*p) for all p>=0. The positive-rate inverse is (A-l)/B. Revenue is l*(A-l)/B with r(0)=0.',
        'hard_curve': {'A': 2*stock, 'B': stock//10},
        'second_curve': {'A': 12*n, 'B': n},
        'nondegeneracy': 'Hard peak price 10 versus alternative peak price 6. Both have positive ordinary rates. In normalized units (2*sqrt(v)-p)_+ has peak v for 32<=v<=33, so changing the peak threshold can change membership.',
        'terminal_salvage': 0
    }
    return {'instance_id': instance_id, 'size': ('small', 'medium', 'large')[tier], 'scale': n, 'parameters': p, 'construction': c}


def _schema_ok(p):
    keys = ('price_lower', 'price_upper', 'initial_inventory', 'selling_horizon', 'demand_rate_bound', 'demand_slope_lower', 'demand_slope_upper', 'minimum_peak_revenue_rate')
    if any(type(p[key]) not in (int, float) or not -inf < p[key] < inf for key in keys):
        return False
    off = p['shutoff_price']
    if type(off) is not dict:
        return False
    if off != {'kind': 'positive_infinity'}:
        if set(off) != {'kind', 'value'} or off['kind'] != 'finite' or type(off['value']) not in (int, float) or not 0 < off['value'] < inf:
            return False
    law = p['poisson_process']
    return law == {'family': 'poisson', 'rate': 1} and type(law['rate']) in (int, float)


def _audit_curve(p, curve):
    a, b, stock, T, M, low, high, m = [Fraction(p[key]) for key in ('price_lower', 'price_upper', 'initial_inventory', 'selling_horizon', 'demand_rate_bound', 'demand_slope_lower', 'demand_slope_upper', 'minimum_peak_revenue_rate')]
    A, B = Fraction(curve['A']), Fraction(curve['B'])
    if not (0 < a < b and stock > 0 and T > 0 and 0 < low <= B <= high and 0 < A-B*b < A-B*a <= M):
        raise ValueError('curve domain or slope')
    off = p['shutoff_price']
    if off['kind'] == 'finite' and Fraction(off['value']) < A/B:
        raise ValueError('finite shutoff below choke price')
    pu = min(b, max(a, A/(2*B)))
    peak = pu*(A-B*pu)
    if not 0 < m <= peak:
        raise ValueError('peak floor')
    pc = min(b, max(a, (A-stock/T)/B))
    pd = max(pu, pc)
    duration = min(T, stock/(A-B*pd))
    return {
        'ordinary_rate_interval': [float(A-B*b), float(A-B*a)],
        'choke': float(A/B), 'rate_quadratic_coefficient': float(-1/B),
        'inverse_slope_magnitude': float(1/B), 'inverse_lipschitz_limit': float(1/low),
        'peak_revenue_rate': float(peak), 'pu': float(pu), 'pc': float(pc), 'pD': float(pd),
        'ordinary_duration': float(duration), 'off_duration': float(T-duration),
        'consumption': float(duration*(A-B*pd)), 'benchmark_revenue': float(duration*pd*(A-B*pd))
    }


def shutoff_policy(instance, time, past_prices, past_sales):
    return dict(instance['parameters']['shutoff_price'])


def _grid(instance):
    n = instance['scale']
    h = isqrt(isqrt(n))
    k = h if h**4 == n else h+1
    p = instance['parameters']
    a, b = Fraction(p['price_lower']), Fraction(p['price_upper'])
    return [a + (b-a)*i/k for i in range(k)]


def algorithm1_quote(instance, completed_test_counts, sold_before):
    # Append one count at each scheduled test endpoint. Charge the outstanding
    # quote for an arrival, debit one unit, then obtain the subsequent quote.
    # Stop at T. No terminal payment is due for unsold units.
    p = instance['parameters']
    if sold_before >= p['initial_inventory']:
        return dict(p['shutoff_price'])
    grid = _grid(instance)
    k = len(grid)
    if len(completed_test_counts) < k:
        chosen = len(completed_test_counts)
    else:
        # Delta=T/k^2. The common positive factors cancel in each ranking.
        u = max(range(k), key=lambda i: grid[i]*completed_test_counts[i])
        c = min(range(k), key=lambda i: abs(k*k*completed_test_counts[i]-p['initial_inventory']))
        chosen = max(u, c)
    price = grid[chosen]
    return {'kind': 'ordinary', 'index': chosen, 'price_fraction': [price.numerator, price.denominator]}


def _ceil_ratio(a, b):
    return -(-a//b)


def _mode(k):
    unit = 1 << 44
    radius = min(k, 8*(isqrt(k)+1))
    retained = full = unit
    tails = []
    for left in (True, False):
        lo = hi = unit
        for j in range(1, radius+1):
            num, den = (k-j+1, k) if left else (k, k+j)
            lo = lo*num//den
            hi = _ceil_ratio(hi*num, den)
            retained += lo
            full += hi
        tail = _ceil_ratio(hi*(k-radius), radius) if left else _ceil_ratio(hi*k, radius+1)
        tails.append(tail)
        full += tail
    return {'mean': k, 'index': k, 'radius': radius, 'unit': unit, 'retained_lower': retained, 'full_upper': full, 'tail_upper': tails, 'interval': [_edge(Fraction(unit,full),False), _edge(Fraction(unit,retained),True)]}


def _paper(instance, mode_upper):
    p = instance['parameters']
    grid = _grid(instance)
    k = len(grid)
    a, b, T, stock, low, high, m = [Fraction(p[key]) for key in ('price_lower', 'price_upper', 'selling_horizon', 'initial_inventory', 'demand_slope_lower', 'demand_slope_upper', 'minimum_peak_revenue_rate')]
    tau = T/k
    delta = tau/k
    pivot = min(b, max(a, b/2))
    endpoint = max(Fraction(0), (m-high*pivot*(b-pivot))/b)
    floors = [endpoint+low*(b-q) for q in grid]
    mu = delta*sum(floors) + (T-tau)*min(floors)
    sales_floor = stock*mu/(stock+mu+1)
    ceiling = b*min(stock, T*p['demand_rate_bound'])
    zero = [0]*k
    one = [0]*(k-1)+[1]
    return {
        'scope': 'Algorithm 1 with pre-sale payment and post-sale shutoff',
        'kappa': k, 'tau': float(tau), 'delta': float(delta),
        'test_window': '[i*T/kappa^2,(i+1)*T/kappa^2) for zero-based i',
        'grid': [[q.numerator,q.denominator] for q in grid], 'tie_break': 'lowest index for each extremum',
        'examples': [{'counts': z, 'next_offer': algorithm1_quote(instance,z,sum(z))} for z in (zero,one)],
        'on_depletion': algorithm1_quote(instance,[],p['initial_inventory']),
        'rate_floor_at_b': _edge(endpoint,False), 'clock_floor_if_no_stockout': _edge(mu,False),
        'uniform_revenue_lower': _edge(a*sales_floor,False), 'uniform_benchmark_upper': _edge(ceiling,True),
        'uniform_regret_upper_transaction_convention': _edge(1-a*sales_floor/ceiling,True),
        'hard_curve_regret_upper_transaction_convention': _edge(1-a/b*(1-Fraction(mode_upper)),True), 'replications': 0
    }


def advance(instance, history):
    out = {'status': 'unresolved', 'claim': None, 'objective_sense': 'minimize', 'bound_scope': 'original_model', 'value': None, 'lower_bound': None, 'upper_bound': None, 'evidence': {}}
    try:
        p = instance['parameters']
        c = instance['construction']
        k, n = p['initial_inventory'], instance['scale']
        if type(n) is not int or n not in (100,1000,10000) or type(k) is not int or not 5*n <= k <= 10*n:
            raise ValueError('unsupported stock or market size')
        if instance['size'] != ('small','medium','large')[(100,1000,10000).index(n)] or not _schema_ok(p):
            raise ValueError('tier or parameter schema')
        hard = _audit_curve(p,c['hard_curve'])
        second = _audit_curve(p,c['second_curve'])
        A, B = Fraction(c['hard_curve']['A']), Fraction(c['hard_curve']['B'])
        b, T = Fraction(p['price_upper']), Fraction(p['selling_horizon'])
        if (A-B*b)*T != k or A < 2*B*b:
            raise ValueError('hard curve clearing or peak')
        mode = _mode(k)
        lo, hi = mode['interval']
        floor_jd = Fraction(p['minimum_peak_revenue_rate'])*min(T,Fraction(k)/Fraction(p['demand_rate_bound']))
        evidence = {
            'lower_bound_curve': dict(c['hard_curve']), 'hard_benchmark': hard,
            'alternative_curve': dict(c['second_curve']), 'alternative_benchmark': second,
            'benchmark_lower_all_curves': _edge(floor_jd,False),
            'hard_curve_all_policy_revenue_upper': _edge(b*k*(1-Fraction(lo)),True), 'modal_mass': mode,
            'upper_bound_policy': {'rule': 'shutoff_policy at all times', 'action': shutoff_policy(instance,0,[],[]), 'sales': 0, 'expected_revenue_all_curves': 0, 'worst_case_regret': 1},
            'paper_algorithm_1': _paper(instance,hi)
        }
        out.update({'status': 'verified', 'claim': 'certified_bounds', 'lower_bound': lo, 'upper_bound': 1, 'evidence': evidence})
    except (KeyError, TypeError, ValueError, AttributeError, OverflowError, ZeroDivisionError) as exc:
        out['evidence'] = {'failed_check': str(exc)}
    return {'operation': 'finish', 'result': out}


def _source_imports_ok(source):
    allowed = ('from fractions import Fraction', 'from math import isqrt, nextafter, inf')
    for line in source.splitlines():
        line = line.strip()
        if line.startswith(('import ', 'from ')) and line not in allowed:
            return False
    return True


def _independent_mode(k):
    # Each outward step has multiplier <=1. Flooring adds less than one
    # unit of error, hence step j loses at most j units on either side.
    unit = 1 << 80
    radius = min(k,12*(isqrt(k)+1))
    left = right = retained = unit
    for j in range(1,radius+1):
        left = left*(k+1-j)//k
        right = right*k//(k+j)
        retained += left+right
    omitted = Fraction((left+radius)*(k-radius),radius) + Fraction((right+radius)*k,radius+1)
    return Fraction(unit,retained+radius*(radius+1)+omitted), Fraction(unit,retained)


def _check_paper(instance, paper, hi):
    p = instance['parameters']
    k = paper['kappa']
    if type(k) is not int or not 1 <= k <= 10 or not (k-1)**4 < instance['scale'] <= k**4:
        return False
    T,a,b,m,L,U,x,M = [Fraction(p[key]) for key in ('selling_horizon','price_lower','price_upper','minimum_peak_revenue_rate','demand_slope_lower','demand_slope_upper','initial_inventory','demand_rate_bound')]
    tau, delta = T/k, T/(k*k)
    grid = [Fraction(i*b+(k-i)*a,k) for i in range(k)]
    if paper['grid'] != [[q.numerator,q.denominator] for q in grid] or (paper['tau'],paper['delta']) != (float(tau),float(delta)):
        return False
    candidates = [a,b,min(b,max(a,b/2))]
    endpoint = max(Fraction(0),(m-U*max(q*(b-q) for q in candidates))/b)
    floor_sum = sum(endpoint + L*(b-q) for q in grid)
    mu = delta*floor_sum+(T-tau)*(endpoint+L*(b-grid[-1]))
    rev = a*x*mu/(1+x+mu)
    jd = min(b*x,b*M*T)
    if not (paper['rate_floor_at_b']==_edge(endpoint,False) and paper['clock_floor_if_no_stockout']==_edge(mu,False) and paper['uniform_revenue_lower']==_edge(rev,False) and paper['uniform_benchmark_upper']==_edge(jd,True) and paper['uniform_regret_upper_transaction_convention']==_edge(1-rev/jd,True) and paper['hard_curve_regret_upper_transaction_convention']==_edge(1-a/b*(1-Fraction(hi)),True)):
        return False
    examples = paper['examples']
    for example,z,i in zip(examples,([0]*k,[0]*(k-1)+[1]),(0,k-1)):
        q = grid[i]
        if example != {'counts':z,'next_offer':{'kind':'ordinary','index':i,'price_fraction':[q.numerator,q.denominator]}}:
            return False
    return len(examples)==2 and paper['replications']==0 and paper['on_depletion']==p['shutoff_price'] and paper['scope']=='Algorithm 1 with pre-sale payment and post-sale shutoff'


def check_certificate(source, instance, result):
    # The caller supplies plain source text and a finished result.
    try:
        if not _source_imports_ok(source) or result['claim'] != 'certified_bounds' or result['status'] != 'verified' or result['value'] is not None or result['objective_sense'] != 'minimize' or result['bound_scope'] != 'original_model':
            return False
        p, c, e = instance['parameters'], instance['construction'], result['evidence']
        k, n = p['initial_inventory'], instance['scale']
        if type(n) is not int or n not in (100,1000,10000) or type(k) is not int or not 5*n <= k <= 10*n:
            return False
        if instance['size'] != ('small','medium','large')[(100,1000,10000).index(n)] or not _schema_ok(p):
            return False
        a,b,T = (Fraction(p[key]) for key in ('price_lower','price_upper','selling_horizon'))
        if not (0 < a < b and T > 0):
            return False
        off = p['shutoff_price']
        for curve, label, audit in ((c['hard_curve'],'lower_bound_curve','hard_benchmark'),(c['second_curve'],'alternative_curve','alternative_benchmark')):
            A,B = Fraction(curve['A']),Fraction(curve['B'])
            if e[label] != curve or not (0 < p['demand_slope_lower'] <= B <= p['demand_slope_upper'] and 0 < A-B*b < A-B*a <= p['demand_rate_bound']):
                return False
            if off['kind'] == 'finite' and Fraction(off['value'])*B < A:
                return False
            candidates = [min(b,max(a,z)) for z in (a,b,A/(2*B),(A-Fraction(k)/T)/B)]
            peak = max(z*(A-B*z) for z in candidates)
            jd = max(z*min(k,T*(A-B*z)) for z in candidates)
            record = e[audit]
            if not 0 < p['minimum_peak_revenue_rate'] <= peak or float(jd) != record['benchmark_revenue']:
                return False
            q,d = Fraction(record['pD']),Fraction(record['ordinary_duration'])
            consumption = d*(A-B*q)
            if not (a <= q <= b and 0 <= d <= T and consumption <= k and q*consumption == jd and float(T-d) == record['off_duration'] and float(consumption) == record['consumption']):
                return False
            if label == 'lower_bound_curve' and (T*(A-B*b) != k or A < 2*B*b or jd != b*k):
                return False
        lo,hi = e['modal_mass']['interval']
        inner_lo,inner_hi = _independent_mode(k)
        floor_jd = Fraction(p['minimum_peak_revenue_rate'])*min(T,Fraction(k)/Fraction(p['demand_rate_bound']))
        if e['benchmark_lower_all_curves'] != _edge(floor_jd,False) or e['hard_curve_all_policy_revenue_upper'] != _edge(b*k*(1-Fraction(lo)),True):
            return False
        policy = e['upper_bound_policy']
        return (0 < lo <= inner_lo <= inner_hi <= hi < 1 and result['lower_bound'] == lo and result['upper_bound'] == 1 and policy == {'rule':'shutoff_policy at all times','action':off,'sales':0,'expected_revenue_all_curves':0,'worst_case_regret':1} and _check_paper(instance,e['paper_algorithm_1'],hi))
    except (KeyError, TypeError, ValueError, AttributeError, OverflowError, ZeroDivisionError):
        return False


def regression_checks(source):
    inst = make_instance('small_00001',0)
    res = advance(inst,[])['result']
    def rejects_change(field, value):
        altered = dict(inst, parameters=dict(inst['parameters']))
        altered['parameters'][field] = value
        return not check_certificate(source,altered,res) and advance(altered,[])['result']['status'] == 'unresolved'
    def rejects_id(label):
        try:
            _id_parts(label)
        except ValueError:
            return True
        return False
    hard = dict(inst['construction']['hard_curve'])
    hard['A'] -= 1
    bad_curve = dict(inst,construction=dict(inst['construction'],hard_curve=hard))
    evidence = res['evidence']
    mass_e = dict(evidence,modal_mass=dict(evidence['modal_mass'],interval=[0.5,0.6]))
    bad_mass = dict(res,evidence=mass_e,lower_bound=0.5)
    paper = evidence['paper_algorithm_1']
    bad_grid = dict(evidence,paper_algorithm_1=dict(paper,grid=[]))
    bad_upper = dict(evidence,paper_algorithm_1=dict(paper,uniform_regret_upper_transaction_convention=0))
    bad_path = dict(evidence,hard_benchmark=dict(evidence['hard_benchmark'],pD=5))
    k = len(_grid(inst))
    return {
        'baseline': check_certificate(source,inst,res),
        'original_import_re_rejected': not check_certificate('import re\n'+source,inst,res),
        'invalid_clock_rejected': rejects_change('poisson_process',{'family':'poisson','rate':2}),
        'boolean_rate_rejected': rejects_change('poisson_process',{'family':'poisson','rate':True}),
        'premature_shutoff_rejected': rejects_change('shutoff_price',{'kind':'finite','value':11}),
        'hard_curve_mismatch_rejected': not check_certificate(source,bad_curve,res) and advance(bad_curve,[])['result']['status']=='unresolved',
        'altered_mode_rejected': not check_certificate(source,inst,bad_mass),
        'invalid_benchmark_path_rejected': not check_certificate(source,inst,dict(res,evidence=bad_path)),
        'invalid_test_grid_rejected': not check_certificate(source,inst,dict(res,evidence=bad_grid)),
        'altered_policy_bound_rejected': not check_certificate(source,inst,dict(res,evidence=bad_upper)),
        'supplementary_upper_rejected': not check_certificate(source,inst,dict(res,upper_bound=paper['uniform_regret_upper_transaction_convention'])),
        'claimed_attainment_rejected': not check_certificate(source,inst,dict(res,value=res['lower_bound'])),
        'id_aliases': _id_parts('S-00002')==_id_parts('small_00002')==(0,1) and _id_parts(3)==(2,0) and _id_parts('M_65536')==(1,65535),
        'out_of_range_ids_rejected': rejects_id(-1) and rejects_id('small_65537'),
        'observed_count_decision': algorithm1_quote(inst,[0]*k,0)['index']==0 and algorithm1_quote(inst,[0]*(k-1)+[1],1)['index']==k-1,
        'depletion': algorithm1_quote(inst,[],inst['parameters']['initial_inventory'])==inst['parameters']['shutoff_price']
    }
