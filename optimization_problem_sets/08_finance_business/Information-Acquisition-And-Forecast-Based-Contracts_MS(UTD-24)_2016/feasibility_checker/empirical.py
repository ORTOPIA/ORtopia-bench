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


def constant(case, sol):
    """A scalar pair offers the same contract at every report.
    All reports tie, optimal effort equals the commission, and scale*(1/s-1)
    is minimized uniquely at s=1. Check ex ante participation directly.
    """
    if set(sol) - {'alpha', 'beta', 'effort', 'induced_sigma', 'ex_ante_agent_utility', 'expected_principal_profit', 'all_menu_upper', 'status', 'solve_seconds', 'policy'}:
        raise NotImplementedError('Supply a report-independent pair of scalar contract coefficients')
    a, b = (sol['alpha'], sol['beta'])
    assert all((type(q) in (float, int) and math.isfinite(q) for q in (a, b)))
    assert a >= 0 and case['v'] < case['c'] < case['c_prime'] < 1+case['c'] and case['information_cost_scale']>0
    from statistics import NormalDist
    gap = case['c_prime']-case['v']
    normal = NormalDist()
    rho = gap*normal.pdf(normal.inv_cdf((case['c_prime']-case['c'])/gap))
    m = case['mu_theta']
    utility = a * (m + a / 2) + b
    assert utility >= -1e-09
    sig = case['sigma_theta2'] + case['sigma_eps2']
    v = m + a - a * a / 2 - rho*math.sqrt(sig) - utility
    for key, target in [('effort', a), ('induced_sigma', 1), ('ex_ante_agent_utility', utility), ('expected_principal_profit', v)]:
        if key in sol:
            assert type(sol[key]) in (int, float) and abs(sol[key] - target) <= 1e-09
    return v

from statistics import NormalDist
def smooth(c,d,g):
    # Write u = report - mu and t=sqrt(prior variance). Define
    # A(u)=1+d*erf(u/(sqrt(2)t)), V(u)=g+u+d*(E|u+tZ|-E|tZ|), Z standard normal.
    # Transfer B(u)=V(u)-A(u)*(u+mu+A(u)/2).
    # Since V'=A and V''=d*sqrt(2/pi)/t*exp(-u^2/(2t^2))>0,
    # deviating to any report gives the tangent to V, strictly below V off the truth.
    assert c['acquisition_cost']=='Gamma(s)=scale*(1/s-1), 0<s<=1'
    assert c['v']<c['c']<c['c_prime']<1+c['c'] and c['information_cost_scale']>0
    assert type(d) in (int,float) and 0<d<=1 and type(g) in (int,float) and math.isfinite(g)
    t2=c['sigma_theta2'];noise=c['sigma_eps2'];K=c['information_cost_scale']
    assert t2>0 and noise>0
    # The seller's value g+d*sqrt(2*t2/pi)*(sqrt(2-s^2)-1)-K*(1/s-1)
    # is strictly concave on (0,1] and tends to -infinity at 0.
    D=d*math.sqrt(2*t2/math.pi)
    l=0.;h=1.
    if K>=D:sigma=1.
    else:
        for _ in range(88):
            z=(l+h)/2
            if K*math.sqrt(2-z*z)>D*z**3:l=z
            else:h=z
        sigma=(l+h)/2
    V=t2*(1-sigma**2)
    info=K*(1/sigma-1)
    net=g+D*(math.sqrt(2-sigma*sigma)-1)-info
    # E[erf(U/(sqrt(2)t))^2] is the sign covariance of two centered
    # Gaussians with shared U and independent variance-t^2 noises.
    second=1+d*d*(2/math.pi)*math.asin(V/(V+t2))
    gap=c['c_prime']-c['v'];N=NormalDist()
    rho=gap*N.pdf(N.inv_cdf((c['c_prime']-c['c'])/gap))
    risk=rho*math.sqrt(t2*sigma*sigma+noise)
    score=c['mu_theta']+1-second/2-info-risk-net
    return dict(sigma=sigma,utility=net,information_cost=info,effort_second_moment=second,mismatch=risk,value=score)
def evaluate(case,sol):
    if 'menu' not in sol:return constant(case,sol)
    assert set(sol)=={'menu','spread','intercept','induced_sigma','expected_principal_profit'}
    assert sol['menu']=='smooth_truthful_erf'
    r=smooth(case,sol['spread'],sol['intercept'])
    assert 0<r['sigma']<=1 and r['utility']>=-1e-9
    assert abs(r['sigma']-sol['induced_sigma'])<=1e-9 and abs(r['value']-sol['expected_principal_profit'])<=1e-9
    return r['value']
