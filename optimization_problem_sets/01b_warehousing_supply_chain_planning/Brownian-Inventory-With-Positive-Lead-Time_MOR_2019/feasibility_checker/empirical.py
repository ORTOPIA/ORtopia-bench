"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F


def evaluate(c,s):
    actual = c["selected_days"]
    v=[F(x) for d,x in actual];n=len(v);a=sum(v)/n;var=sum((x-y)**2 for x in v for y in v)/(2*n*n)
    assert var==F(s['sigma_squared'])>0 and -a==F(s['mu'])
    assert c['up_cost']==c['down_cost']==c['holding']==c['lead_days']==1 and c['backlog']==3
    g=float(F(c['discount_per_day']));d=float(F(c['impulse_delay_days']));sd=math.sqrt(var);q=s['impulse']
    assert type(q) in (int,float) and 0 <= q < math.inf
    assert 0<g*math.exp(g*c['lead_days'])<3 and F(s['global_lower_bound_exact'])==a/F(c['discount_per_day'])
    # Numerical cross-check in x=sqrt(gamma*t). At x=10, exponential tail below 1e-35.
    cut=math.sqrt(g*(c['lead_days']+d))
    def f(x,q0):
     if x==0:return 0.
     st=sd*x/math.sqrt(g);z=q0/st
     h=q0+4*(st*math.exp(-z*z/2)/math.sqrt(2*math.pi)-q0*.5*math.erfc(z/math.sqrt(2)))
     return 2*x*math.exp(-x*x)*h/g
    def integrate(l,r,q0,n=12000):
     step=(r-l)/n
     return step/3*(f(l,q0)+f(r,q0)+sum((4 if i%2 else 2)*f(l+i*step,q0) for i in range(1,n)))
    cash=float(a)/g+math.exp(-g*d)*q
    cost=cash+integrate(0,cut,0)+integrate(cut,10,q)
    base=float(a)/g+integrate(0,10,0)
    delta=-math.expm1(-g*(c['lead_days']+d))/g
    v0=sd*math.sqrt(2)/g**1.5
    center=cash+q/g+0.5*v0
    assert s['policy_cost_lower']<=center-q*delta<=cost<=center+3*q*delta<=s['policy_cost_upper']
    assert abs(base-s['baseline_policy_cost'])<1e-4 and s['global_optimum_proven'] is False

    return cost



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'III-07') != 'III-07':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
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
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "Constant replenishment plus a delayed impulse. Cost checked by numerical quadrature.",
            "optimality_checked": False, "value": score}
