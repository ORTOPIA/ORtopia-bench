"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'I013') != 'I013':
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
    except (FileNotFoundError) as exc:
        return {"passed": None, "category": "missing_artifact", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "empirical decision constraints",
            "optimality_checked": False, "value": score}


def evaluate(case,sol):
    cap=[b[1] for b in case["bins"]]
    demand=[item[3] for item in case["items"]]
    x=sol["x_open_bin_indices"]
    y=sol["y_unique_bin_per_item"]
    z=sol["z_satisfied_window_bitmasks"]
    m=len(cap)
    h=len(case["start_us"])
    assert len(set(x))==len(x) and all(type(i) is int and 0<=i<m for i in x)
    assert len(y)==len(demand) and all(type(i) is int for i in y) and set(y)<=set(x)
    assert len(z)==m and all(type(q) is int and 0<=q<2**h for q in z)
    loads=[[0]*h for _ in cap]
    for j,d in zip(y,demand):
        for w,a in enumerate(d):
            loads[j][w]+=a
    for j,q in enumerate(z):
        assert h-q.bit_count()<=case["risk"]["allowed_violations_per_bin"]
        for w,total in enumerate(loads[j]):
            M=case["big_m_by_window"][w]
            assert total+(M-cap[j])*((q>>w)&1)<=M
    from fractions import Fraction
    cost=case['cost']
    assert cost['each_active_host']==1 and cost['each_assignment']==0
    assert case['risk']['probability_numerators']==[1]*h and case['risk']['probability_denominator']==h
    copied=sum(max(i[3]) for i,j in zip(case['items'],y) if i[2]!=case['bins'][j][0])
    return len(x) * cost['each_active_host'] + len(y)*cost['each_assignment'] + Fraction(copied,case['physical_capacity'])
