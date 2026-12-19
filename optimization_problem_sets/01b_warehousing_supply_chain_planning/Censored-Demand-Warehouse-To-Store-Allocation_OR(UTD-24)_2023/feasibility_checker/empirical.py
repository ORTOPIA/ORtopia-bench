"""Independent primal checks for the registered empirical instance."""
import json
import math

from itertools import product
from fractions import Fraction as Q

def integrate(f,l,r,knots):
    terms=sorted({l,r}|{v for v in knots if l<v<r})
    return sum((y-x)*(f(x)+4*f((x+y)/2)+f(y))/6 for x,y in zip(terms,terms[1:]))


def evaluate(c, s):
    lo,mid,hi = map(Q,c["support"])
    bins = [(lo,mid),(mid,hi)]
    masses = []
    for store in c["stores"]:
        p = Q(store["lower_bin_probability"])
        masses.append((p,1-p))
    W = Q(c["warehouse_stock"])
    assert c["initial_on_hand"] == [0]*4
    b=Q(c['shortage_cost']);h=Q(c['holding_cost']);ship_cost=Q(c['shipping_cost'])
    assert c['periods']==2 and c['disposal_cost']==0
    def charge(i,x):
        return sum(w/(r-l)*integrate(lambda d:b*max(0,d-x)+h*max(0,x-d),l,r,[x]) for (l,r),w in zip(bins,masses[i]))

    assert 0 <= Q(s["policy"]["day1_share"]) <= 1
    assert type(s["policy"]["stockout_weight"]) is int and s["policy"]["stockout_weight"] > 0
    fraction=Q(s['policy']['day1_share']); weight=s['policy']['stockout_weight']
    first=W*fraction/4
    val=sum(charge(i,first) for i in range(4))+ship_cost*W
    mass=Q(0)
    for mask in product([0,1],repeat=4):
        priorities=[weight if flag else 1 for flag in mask]
        orders=[(W-4*first)*p/sum(priorities) for p in priorities]
        assert min(orders)>=0 and 4*first+sum(orders)==W
        probs=[];costs=[]
        for i,(flag,order) in enumerate(zip(mask,orders)):
            prob=cost=Q(0)
            for (l,r),w in zip(bins,masses[i]):
                start=max(first,l) if flag else l
                end=r if flag else min(first,r)
                if end<=start:continue
                prob+=w*(end-start)/(r-l)
                cost+=w/(r-l)*integrate(lambda d:charge(i,order+max(0,first-d)),start,end,
                                         [first+order-y for y in (lo,mid,hi)])
            probs.append(prob); costs.append(cost)
        from math import prod
        mass+=prod(probs)
        val+=sum(costs[i]*prod(probs[:i]+probs[i+1:]) for i in range(4))

    assert mass == 1 and val == Q(s["exact_feasible_expected_cost"]), "Incorrect policy cost"
    return val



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
