"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F
from math import comb, factorial, floor, ceil

def require(cond,msg):
    if not cond: raise ValueError(msg)

def weights():
    # Closed rational Newton-Cotes integration weights on 0,1/8,...,1.
    nodes=[F(i,8) for i in range(9)]
    result=[]
    for i,u in enumerate(nodes):
        poly=[F(1)]; denom=F(1)
        for j,v in enumerate(nodes):
            if j==i: continue
            new=[F(0)]*(len(poly)+1)
            for k,val in enumerate(poly):
                new[k]-=v*val; new[k+1]+=val
            poly=new; denom*=u-v
        result.append(sum(p/(k+1) for k,p in enumerate(poly))/denom)
    return result

def moments(c):
    w=c["uniform_width_m"]; lm=c["loop_length_m"]
    weights9=weights(); totals=[F(0)]*4
    # Integrate the actual degree-seven relative-offset density on each knot interval.
    # Direction changes and corners of shortest-path distance are additional cuts.
    for i,row in enumerate(c["od_riders_per_hour"]):
        for j,mass in enumerate(row):
            if not mass: continue
            left=c["nodes"][j]["chainage_m"]-c["nodes"][i]["chainage_m"]-4*w
            right=left+8*w
            knots=sorted({F(left+k*w) for k in range(9)} | {F(k*lm,2) for k in range(floor(2*left/lm)-1,ceil(2*right/lm)+2) if left<F(k*lm,2)<right})
            part=[F(0)]*4
            for l,r in zip(knots,knots[1:]):
                mid=(r+l)/2; direction=int(mid%lm>F(lm,2))
                for ix,weight in enumerate(weights9):
                    u=l+(r-l)*ix/8
                    val=sum((-1)**k*comb(8,k)*max(u-left-k*w,0)**7 for k in range(9))/F(factorial(7)*w**8)
                    require(val>=0,"negative density")
                    q=val*weight*(r-l)
                    distance=min(u%lm,(-u)%lm)/1000
                    part[direction]+=q
                    part[direction+2]+=q*distance
            require(sum(part[:2])==1,"kernel not unit mass")
            totals=[a+b*mass for a,b in zip(totals,part)]
    return totals


def evaluate(c, s):
    ring = c["loop_length_m"]
    n1,n2,q1,q2 = moments(c)
    N,Q = n1+n2,q1+q2
    if s["m"] != {"cw":1,"ccw":1} or F(s["T"]) != 1:
        raise NotImplementedError("This witness describes a constant all-stop policy")
    L=F(ring,1000); h1,h2=[F(s["headway_hours"][k]) for k in ['cw','ccw']]; spacing=F(s['constant_spacing_km'])
    require(s['m']=={'cw':1,'ccw':1} and F(s['T'])==1 and spacing>0 and min(h1,h2)>=F(1,60),"functional decisions and headway")
    require(max(h1*n1,h2*n2)<=80,"continuous capacity envelope")
    f=1/h1+1/h2; invv=F(1,25)+1/(120*spacing)
    terms=[N*spacing/4,(h1*n1+h2*n2)/2,Q*invv,F(0),F(59,1000)*L*f,F(1633,500)*L*f*invv,F(8,5)*L,F(14,250)*L/spacing]
    keys=['UT_a','UT_w','UT_v','UT_t','AC_K','AC_H','AC_I','AC_S']
    require(all(F(s['components_exact'][k])==v for k,v in zip(keys,terms)),"cost components")
    upper=sum(terms); require(upper==F(s['objective_exact']),"objective")

    return upper



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'III-05') != 'III-05':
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
    return {"passed": True, "category": "verified", "scope": "Constant all-stop service and continuous capacity constraints",
            "optimality_checked": False, "value": score}
