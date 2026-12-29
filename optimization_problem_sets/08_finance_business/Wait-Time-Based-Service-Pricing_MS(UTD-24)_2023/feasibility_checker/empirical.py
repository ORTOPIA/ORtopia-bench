"""Independent primal checks for the registered empirical instance."""
import json
import math

def evaluate(c, s):
    cap, slope, lam = c["max_paid_hours"], c["utility_slope_at_zero"], c["Lambda"]
    p = s["idle_price"]
    assert 0 <= p <= slope and s["busy_price"] >= 0, "Invalid price"
    if s["busy_price"] != slope:
        raise NotImplementedError("This replay supports policies admitting arrivals only when idle")
    hours = cap*(1-p/slope)
    assert math.isclose(hours, s["accepted_hours"])
    value = lam*p*hours/(1+lam*hours)
    assert math.isclose(value,s["expected_USD_per_hour"]), "Renewal reward mismatch"
    return value



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        if isinstance(decisions, dict) and decisions.get("form") == "workload_threshold_root_v1":
            _verify_policy = _certificate_checker()
            result = _verify_policy(instance, decisions)
            return dict(passed=True, category="verified", feasibility_passed=True,
                        scope="Average reward/cost optimality certificate",
                        optimality_checked=True, objective_verified=True, value=result["value"])
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


def _certificate_checker():
    from fractions import Fraction as F
    from pathlib import Path
    from hashlib import sha256
    import json,sys
    def parse(path):
     x=json.loads(path.read_bytes(),parse_float=F)
     assert x['utility']=='U(t)=v*t-v*t^2/(2*C)' and x['waiting_cost']=='c(w)=p_ref*w'
     v,h,C,L=map(F,[x['utility_slope_at_zero'],x['median_effective_USD_per_hour'],x['max_paid_hours'],x['Lambda']])
     assert min(v,h,C,L)>0
     return v,h,C,L
    def parameters(inp,g):
     v,h,C,L=inp;q=v/C
     assert 0<g<v
     t=(v-g)/(2*q)
     W=(v-g)**2/(2*q*h)
     assert 0<W<t and 2*t<C and W<v*C/(2*h)
     return t,W,v-q*t
    def moment(n):
     u=F(1,4)
     return u**(n+2)/(n+1)+2*(1-F(1,2)**(2*n+3))/(2*n+3)-(1-u**(n+2))/(n+2)
    def residual(inp,g,N=38):
     v,h,C,L=inp
     t,W,_=parameters(inp,g)
     a=L*W;poly=F(0);term=F(1)
     for n in range(N+1):
      c=moment(n)
      assert 0<c<=F(1,4)
      poly+=c*term
      term*=a/(n+1)
     assert a<N+2
     # Tail of exp(a x) on 0<=x<=1, times a kernel between 0 and 1/4.
     remainder=term/(4*(1-a/(N+2)))
     lower=L*(h*W/2+2*h*L*W*W*poly)-g
     return lower,lower+2*h*L*L*W*W*remainder
    def _verify_policy(path,decisions):
     if not __debug__:raise RuntimeError('Assertions required')
     inp=parse(path)
     a,b=map(F,decisions['root_bracket'])
     assert 0<a<b and b-a<F(1,10**28)
     ra=residual(inp,a);rb=residual(inp,b)
     assert ra[0]>0>rb[1]
     A=decisions
     assert A==dict(form='workload_threshold_root_v1',root_bracket=[str(a),str(b)],action='zero_to_W: t=max(t0,sqrt(2*h*w/q)), p=v-q*t; above_W: p=v')
     return dict(independent_pass=True,lower=str(a),upper=str(b),residual_left=float(ra[0]),residual_right=float(rb[1]),value=float((a+b)/2))
    return _verify_policy
