"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object or list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


import statistics

def integrate(f, a, b, tol=1e-08):

    def step(l, r, fl, fm, fr, coarse, eps, depth):
        m = (l + r) / 2
        f1 = f((l + m) / 2)
        f2 = f((m + r) / 2)
        s1 = (m - l) * (fl + 4 * f1 + fm) / 6
        s2 = (r - m) * (fm + 4 * f2 + fr) / 6
        if depth == 0 or abs(s1 + s2 - coarse) <= 15 * eps:
            return s1 + s2 + (s1 + s2 - coarse) / 15
        return step(l, m, fl, f1, fm, s1, eps / 2, depth - 1) + step(m, r, fm, f2, fr, s2, eps / 2, depth - 1)
    m = (a + b) / 2
    fa = f(a)
    fm = f(m)
    fb = f(b)
    return step(a, b, fa, fm, fb, (b - a) * (fa + 4 * fm + fb) / 6, tol, 26)

def constant(case, sol):
    """Charge one constant price at positive inventory and stop at stockout."""
    if set(sol) - {'positive_stock_price_USD', 'policy', 'policy_value_USD', 'status', 'candidate_prices', 'search_seconds', 'full_policy_upper_USD'}:
        raise NotImplementedError('Use one scalar positive_stock_price_USD')
    p = sol['positive_stock_price_USD']
    assert type(p) in (int, float) and p >= 0 and math.isfinite(p)
    seq = case['evidence']['daily_entries']
    rate = sum(seq) / len(seq)
    m = case['evidence']['displayed_USD']
    shape = case['gamma_shape']
    br = case['gamma_rate_days']
    disc = case['alpha_per_day']
    s = math.exp(-p / m)
    C = case['inventory']
    assert math.isclose(shape / br, rate) and math.isclose(shape / br ** 2, statistics.variance(seq) - rate)

    def by_gamma(y):
        if y == 0:
            return 0.0
        q = s * y / (br * disc + s * y)
        return math.exp((shape - 1) * math.log(y) - y - math.lgamma(shape)) * p * sum((q ** j for j in range(1, C + 1)))
    v = sum((integrate(by_gamma, i, i + 1, 1e-11) for i in range(150)))
    if 'policy_value_USD' in sol:
        assert abs(v - sol['policy_value_USD']) < 1e-05
    return v

def kernel(discounts,step):
    # exp((diag(-discounts) + superdiag(1))*step) by Taylor recursion.
    n=len(discounts)
    expB=[[float(i==j) for j in range(n)] for i in range(n)]
    v=[row[:] for row in expB]
    for k in range(1,180):
        limit=0.
        for i in range(n):
            for j in range(n-1,i-1,-1):
                r=step/k*(-discounts[j]*v[i][j]+(v[i][j-1] if j>i else 0))
                v[i][j]=r;expB[i][j]+=r;limit=max(limit,abs(r))
        if limit<1e-16 and k>n:return expB
    raise ArithmeticError('Matrix convergence')
def posterior(c,s):
    assert set(s)=={'policy','exposure_cutoffs','prices_by_exposure_and_sales','policy_value_USD'}
    assert s['policy']=='gamma_exposure_and_sales'
    discount=c['alpha_per_day'];shape=c['gamma_shape'];br=c['gamma_rate_days'];C=c['inventory'];m=c['wtp_exponential_mean_USD']
    counts=c['evidence']['daily_entries']
    assert m==c['evidence']['displayed_USD'] and math.isclose(shape/br,sum(counts)/len(counts)) and math.isclose(shape/br**2,statistics.variance(counts)-shape/br)
    assert discount>0 and min(C,m,shape,br)>0
    boundaries=[0.]+s['exposure_cutoffs'];p=s['prices_by_exposure_and_sales']
    assert boundaries==sorted(set(boundaries)) and all(math.isfinite(a) for a in boundaries)
    assert len(p)==len(boundaries) and all(len(row)==C and all(type(v) in (float,int) and math.isfinite(v) and v>=0 for v in row) for row in p)
    widths=[b-a for a,b in zip(boundaries,boundaries[1:])]
    d=[[discount*math.exp(price/m) for price in row] for row in p]
    mats=[kernel(r,z) for r,z in zip(d,widths)]
    def gamma(y):
        if y==0:return 0.
        rate=y/br
        out=[0.]*C
        for h in range(len(p)-1,-1,-1):
            v=[0.]*(C+1)
            for j in range(C-1,-1,-1):v[j]=rate/(rate+d[h][j])*(p[h][j]+v[j+1])
            if h==len(p)-1:
                out=v[:C]
            else:
                factor=math.exp(-rate*widths[h]);matrix=mats[h]
                out=[v[i]+factor*sum(rate**(j-i)*matrix[i][j]*(out[j]-v[j]) for j in range(i,C)) for i in range(C)]
        return out[0]*math.exp((shape-1)*math.log(y)-y-math.lgamma(shape))
    return sum(integrate(gamma,j,j+1,1e-10) for j in range(150))
def evaluate(case,sol):
    if 'prices_by_exposure_and_sales' not in sol:return constant(case,sol)
    value=posterior(case,sol)
    assert abs(value-sol['policy_value_USD'])<1e-5
    return value
