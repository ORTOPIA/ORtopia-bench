"""Independent primal checks for the registered empirical instance."""
import json
import math
from fractions import Fraction as Q


def evaluate(x,dec):
    law=dec['coupling']
    assert law['U']=='uniform on [0,1]' and law['V']=='if U<cut then U else 1+cut-U'
    assert law['X']=='marginal quantile at U' and law['Y']=='marginal quantile at V'
    cut=Q(law['cut']);assert 0<=cut<=1
    r=Q(x['interval_halfwidth'])
    def cells(key):
        total=0;last=Q(0);q=[]
        for z,n in x[key]:
            left=max(Q(0),Q(z)-r);right=Q(z)+r
            assert left>=last
            last=right
            a=Q(total,x['mass_denominator']);total+=n;b=Q(total,x['mass_denominator'])
            m=(right-left)/(b-a)
            q.append((a,b,left-m*a,m))
        assert total==x['mass_denominator']
        return q
    X,Y=cells('X'),cells('Y')
    def pieces(threshold):
        # Intersect each X quantile interval with both possible preimages of every Y interval.
        for a,b,x0,x1 in X:
            for c,d,y0,y1 in Y:
                for l,h,u,v in [(max(a,c),min(b,d,threshold),x0+y0,x1+y1),
                                 (max(a,threshold,1+threshold-d),min(b,1+threshold-c),x0+y0+(1+threshold)*y1,x1-y1)]:
                    if h>l:
                        left,right=sorted((u+v*l,u+v*h))
                        yield left,right,h-l
    comp=list(pieces(cut))
    assert sum(m for _,_,m in comp)==1
    knots=sorted(set([Q(0)]+[z for a,b,_ in comp for z in (a,b)]))
    def primitive(p):
        if p<=Q(1,2):return p*p-2*p**3/3
        return p-p*p+2*p**3/3-Q(1,6)
    exact=Q(0)
    for a,b in zip(knots,knots[1:]):
        mass=Q(0);slope=Q(0)
        for l,h,m in comp:
            if h<=a:continue
            if l>=b:mass+=m
            else:
                assert l<=a<b<=h
                mass+=(h-a)*m/(h-l);slope+=m/(h-l)
        if slope:
            exact+=(primitive(mass)-primitive(mass-(b-a)*slope))/slope
        else:
            raw=2*mass*(1-mass)
            exact+=(b-a)*(raw if 2*mass<=1 else 1-raw)
    assert exact==Q(dec['integral_proof']['exact_value'])
    assert Q(str(dec['objective_interval'][0]))<=exact<=Q(str(dec['objective_interval'][1]))
    return exact



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0532-REAL45-R3') != 'P0532-REAL45-R3':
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
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}
