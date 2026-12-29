"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F


def evaluate(c, s):
    target, reserve = s["target"], s["reserve"]
    assert type(target) is int and 0 <= target <= c["customer_buffer_kg"]
    assert type(reserve) is int and 0 <= reserve <= c["supplier_buffer_kg"]
    dist = {int(k):v for k,v in c["demand_days"].items()}
    dispatch_cost = c["fixed_dispatch_cost"] + 2*c["one_way_distance_in_route_units"]*c["variable_cost_per_route_unit"]
    g = F(s["average_cost"])
    H = {tuple(map(int,k.split(","))):F(v) for k,v in s["reachable_bias"].items()}
    assert len(H) == len(s["reachable_bias"])
    visited, queue = set(), [tuple(c["initial_kg"])]
    while queue:
        state = queue.pop()
        if state in visited:
            continue
        visited.add(state)
        a,b = state
        sent = min(a,c["shipment_kg"],max(0,target-b))
        sold = max(0,a-sent-reserve)
        u,v = a-sent-sold, b+sent
        assert 0 <= u <= a and 0 <= v <= c["customer_buffer_kg"]
        total = F(0)
        for o,p in zip(c["supply_kg"], c["supply_probabilities"], strict=True):
            for dem,count in dist.items():
                inv = min(c["supplier_buffer_kg"],u+o), max(0,v-dem)
                assert inv in H, "Missing reachable inventory bias"
                queue.append(inv)
                net = (dispatch_cost*int(sent>0) + F(c["holding_customer"])*inv[1]
                       + F(c["holding_supplier"])*inv[0] + F(c["lost_sale"])*max(0,dem-v)
                       - F(c["external_sale_per_kg"])*(sold+max(0,u+o-c["supplier_buffer_kg"])))
                total += F(p)*F(count,sum(dist.values()))*(net+H[inv])
        assert total == g+H[state], "Average cost balance violated"
    assert visited == set(H), "Unreachable bias states"
    return g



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
        if isinstance(decisions, dict) and "dispatch_sale_kg" in decisions:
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
    from hashlib import sha256
    from fractions import Fraction as Q
    from itertools import combinations, product
    from pathlib import Path
    from collections import Counter
    import json, sys
    def det(rows):
     if not rows:return 1
     return sum((-1)**i*c*det([r[:i]+r[i+1:] for r in rows[1:]]) for i,c in enumerate(rows[0]))
    def _verify_policy(path,decisions):
     if not __debug__:raise RuntimeError('Assertions required')
     data=path.read_bytes(); x=json.loads(data)
     def frac(k):return Q(x[k])
     L=20
     U,V,C=x['supplier_buffer_kg'],x['customer_buffer_kg'],x['shipment_kg']
     demand={int(k):Q(n,sum(x['demand_days'].values())) for k,n in x['demand_days'].items()}
     supply=dict(zip(x['supply_kg'],map(Q,x['supply_probabilities']),strict=True))
     assert all(t%L==0 for t in (U,V,C,*x['initial_kg'],*supply,*demand))
     assert sum(supply.values())==sum(demand.values())==1 and min(*supply.values(),*demand.values())>0
     truck=frac('fixed_dispatch_cost')+2*frac('one_way_distance_in_route_units')*frac('variable_cost_per_route_unit')
     assert x['vehicles']==1 and truck>0
     normals=[[1,0,0,0],[0,1,0,0],[1,1,0,0],[0,0,1,0],[0,0,0,1],[0,0,1,1],[0,-1,0,1],[1,1,-1,-1]]
     dd=Counter(det(m) for m in combinations(normals,4))
     assert sum(dd.values())==70 and set(dd)=={-1,0,1}
     d=decisions
     def point(key):return tuple(map(int,key.split(',')))
     H={point(k):Q(v) for k,v in d['bias'].items()}
     pol={point(k):tuple(v) for k,v in d['dispatch_sale_kg'].items()}
     g=Q(d['average_cost'])
     assert set(H)==set(pol)==set(product(range(0,U+1,L),range(0,V+1,L))) and tuple(x['initial_kg']) in H
     solved=set(); count=0
     for (A,B),bias in H.items():
      for sell in range(0,A+1,L):
       for send in range(0,min(A-sell,C,V-B)+1,L):
        count+=1
        payoff=truck*(send>0)-frac('external_sale_per_kg')*sell
        for dem,pd in demand.items():
         for arr,pa in supply.items():
          u=A-sell-send+arr;v=B+send-dem
          aa=min(U,u);bb=max(v,0)
          payoff+=pd*pa*(frac('holding_supplier')*aa+frac('holding_customer')*bb+frac('lost_sale')*(bb-v)-frac('external_sale_per_kg')*(u-aa)+H[aa,bb])
        assert payoff>=g+bias
        if pol[A,B]==(send,sell):
         assert payoff==g+bias
         solved.add((A,B))
     assert solved==set(H)
     return dict(independent_pass=True,states=len(solved),actions=count,determinants=dict(dd),value=float(g))
    return _verify_policy
