"""Independent population bounds from equations (1)--(7) for piecewise affine intensities."""
from fractions import Fraction as F
from functools import lru_cache
import math


def q(x):
    return F(str(x))


UNIT = 1 << 100


def floorq(x):
    return F((x * UNIT).__floor__(), UNIT)


def ceilq(x):
    return F((x * UNIT).__ceil__(), UNIT)


@lru_cache(maxsize=500)
def exp_neg(x):
    """Enclose exp(-x) by alternating Taylor bounds and directed dyadic squaring."""
    if x < 0:
        raise ValueError("Negative time or loss rate")
    if x == 0:
        return F(1), F(1)
    k = 0
    while x > F(1, 2):
        x /= 2
        k += 1
    series = term = F(1)
    for n in range(1, 42):
        term *= -x/n
        series += term
    lo, hi = floorq(series), ceilq(series-term)
    for _ in range(k):
        lo, hi = floorq(lo*lo), ceilq(hi*hi)
    return lo, hi


def scaled_term(coeff, bounds):
    x,y = (coeff*b for b in bounds)
    return min(x,y),max(x,y)


def idle_costs(p):
    """For b=0 each arrival at s abandons by T with probability 1-exp(-gamma*(T-s))."""
    horizon = q(p["T"])
    rates = list(map(q,p["gamma"]))
    low, high = [F(0)]*len(rates), [F(0)]*len(rates)
    atoms = p["arrival_law"]["atoms"]
    weight = sum(q(atom["weight"]) for atom in atoms)
    for atom in atoms:
        probability=q(atom["weight"])/weight
        times=list(map(q,atom["knots"]))
        arrivals=[list(map(q,row)) for row in atom["rates"]]
        for a,b,left,right in zip(times,times[1:],arrivals,arrivals[1:]):
            dt=b-a
            for i,(g,A,B) in enumerate(zip(rates,left,right)):
                # Integrating (A+slope*(s-a))*exp(-g*(T-s)) gives endpoint terms.
                slope=(B-A)/dt
                la,ua=scaled_term(slope/g**2-A/g,exp_neg(g*(horizon-a)))
                lb,ub=scaled_term(B/g-slope/g**2,exp_neg(g*(horizon-b)))
                area=dt*(A+B)/2
                low[i]+=probability*q(p["p"][i])*max(F(0),area-ua-ub)
                high[i]+=probability*q(p["p"][i])*min(area,area-la-lb)
    assert all(0<=l<=h for l,h in zip(low,high))
    return low,high


def original_bounds(p,staffing):
    """Deterministic full-domain lower bound, a zero-staff plan upper bound and a policy upper bound.

    Taking expectations in (4) and solving the linear mean balance expresses the abandonment cost
    as idle cost minus integral_j p_i [mu_j+(gamma_i-mu_j)exp(-gamma_i*(T-t))] E[X_j(t)] dt.
    Reduce each p_i by a factor alpha_i until T*max_j alpha_i*p_i*max(mu_j,gamma_i)<=c_k
    for every pool k. Its whole-horizon personnel cost then covers any potential saving from that pool.
    Monotonicity in nonnegative penalties proves the lower bound for all admissible b,X.
    """
    low,high=idle_costs(p)
    alpha=[F(1)]*len(low)
    for cidx,kidx,mu in zip(p["activity_class"],p["activity_pool"],p["mu"]):
        i,k=cidx-1,kidx-1
        reward=q(p["T"])*q(p["p"][i])*max(q(mu),q(p["gamma"][i]))
        if reward:
            alpha[i]=min(alpha[i],q(p["c"][k])/reward)
    lower=sum(a*v for a,v in zip(alpha,low)); idle_upper=sum(high)
    payroll=sum(q(b)*q(c) for b,c in zip(staffing,p["c"]))
    floor_out=lambda f: max(0.0,math.nextafter(float(f),-math.inf))
    ceil_out=lambda f: math.nextafter(float(f),math.inf)
    return {"optimal_population_cost_lower":floor_out(lower),"optimal_population_cost_upper":ceil_out(idle_upper),
            "selected_policy_cost_lower":floor_out(max(lower,payroll)),"selected_policy_cost_upper":ceil_out(payroll+idle_upper),
            "zero_staffing_cost_interval":[floor_out(sum(low)),ceil_out(idle_upper)],
            "scaled_penalty_factors":[str(x) for x in alpha],"bound_kind":"deterministic full original model",
            "derivation":"Mean balance and integration of the no-service abandonment hazard; implementation in analytic.py."}
