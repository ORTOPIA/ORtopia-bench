"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0488-calvert-major-oak-2024') != 'P0488-calvert-major-oak-2024':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
from collections import Counter
from itertools import product

def legacy(a, sol):
    Q = F
    d = a['burn_tons']
    z = a['production_tons']
    assert len(d) == len(z) == 4 and sum(d) > sum(z)
    assert (a['horizon'], a['lead_time'], a['supply'], a['holding_cost'], a['lost_sales_penalty'], a['initial_inventory'], a['initial_pipeline']) == (4, 1, 'min(q,Z)', 1, 8, 0, [0])
    hist = Counter()
    values = Counter()
    stock_sets = [set() for _ in range(4)]
    actions = [set() for _ in range(4)]
    for shock in product(range(4), repeat=6):
        w = Q(0)
        cost = Q(8 * sum(d), 4)
        for t in range(1, 5):
            stock_sets[t - 1].add(w)
            q = Q(sol['policy'][str(t)].get(str(w), sol['off_support_order'])) if t < 4 else Q(sol['terminal_order'])
            assert 0 <= q <= max(z)
            actions[t - 1].add(q)
            if t == 1:
                w = min(q, z[shock[0]])
                continue
            demand = d[shock[2 * t - 3]]
            end = max(w - demand, 0)
            cost += end + 8 * max(demand - w, 0)
            if t < 4:
                w = end + min(q, z[shock[2 * t - 2]])
        values[cost] += 1
    ub = sum((x * n for x, n in values.items())) / 4096
    return ub

def verify(a,sol):
    from fractions import Fraction
    if 'paired_triples' not in a:
        return legacy(a, sol)
    assert a['horizon']==4 and a['lead_time']==1 and a['supply']=='min(q,Z)'
    assert a['initial_inventory']==0 and a['initial_pipeline']==[0]
    demand=a['monthly_burn'];sup=a['monthly_receipts']
    assert len(demand)==len(sup)==12 and min(demand+sup)>0
    assert len(a['production_tons'])==len(a['burn_tons'])==4
    assert sum(a['burn_tons'])>sum(a['production_tons'])
    assert sum(demand)>sum(sup) and Fraction(a['probability_per_atom'])==Fraction(1,4)
    assert [sum(demand[j:j+3]) for j in range(0,12,3)]==a['burn_tons']
    assert [sum(sup[j:j+3]) for j in range(0,12,3)]==a['quarter_receipts']
    raw=Counter()
    for j in range(0,12,3):
        for i,k,m in product(range(j,j+3),repeat=3):
            raw[(sup[i]+sup[k]+sup[m],demand[i]+demand[k]+demand[m])]+=1
    scenarios=[(u,v,wt)for (u,v),wt in sorted(raw.items())]
    assert [list(t)for t in scenarios]==a['paired_triples'] and sum(raw.values())==108
    h=Fraction(a['holding_cost']);b=Fraction(a['lost_sales_penalty'])
    assert h>0 and b>0 and a['order_upper_bound']==max(a['production_tons'])
    upper=a['order_upper_bound'];assert max(u for u,v,wt in scenarios)<=upper
    def order(q):
        v=Fraction(q)
        assert 0<=v<=upper
        return v.numerator if v.denominator==1 else v
    default=order(sol['off_support_order']);terminal=order(sol['terminal_order'])
    policies=sol['policy'];assert set(policies)=={'1','2','3'}
    for decisions in policies.values():
        assert all(Fraction(w)>=0 for w in decisions)
        for q in decisions.values():order(q)
    # (starting stock, order already in transit) before receipt. Only the post-receipt inventory indexes the new order.
    states={(0,0):1};value=Fraction(0)
    for t in range(1,5):
        nxt=Counter();left=0;short=0
        for (stock,previous),frequency in states.items():
            for capacity,sales,n in scenarios:
                w=stock+min(previous,capacity)
                q=terminal if t==4 else order(policies[str(t)].get(str(w),default))
                remaining=max(0,w-sales)
                left+=frequency*n*remaining;short+=frequency*n*max(0,sales-w)
                nxt[(remaining,q)]+=frequency*n
        assert sum(nxt.values())==108**t
        value+=(left*h+short*b)/(108**t);states=nxt
    return value
