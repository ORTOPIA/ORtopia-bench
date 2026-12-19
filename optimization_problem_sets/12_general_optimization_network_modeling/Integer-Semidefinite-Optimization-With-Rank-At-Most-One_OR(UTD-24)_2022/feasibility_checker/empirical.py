"""Independent primal checks for the registered empirical instance."""
import json
import math
def evaluate(x,dec):
    v=dec['x']
    assert len(v)==x['n'] and v[0]==1 and all(type(t)==int for t in v)
    linear=[]
    for j,(a,b) in enumerate(x['pair_levels']):
        u,w=v[2*j+1:2*j+3]
        assert u*u+w*w==a*a+b*b
        linear.append(b*u-a*w)
    assert all(linear[i]*linear[j]==0 for i,j in x['links'])
    assert len(set((i,j)for i,j,_,_ in x['edges']))==len(x['edges'])
    assert all(0<=i<j<len(v) for i,j,_,_ in x['edges'])
    value=sum(2*w*v[i]*v[j]for i,j,w,_ in x['edges'])

    if 'objective_value' in dec:
        assert dec['objective_value'] == value, "Quadratic objective mismatch"
    return value



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0543-REAL45-R3') != 'P0543-REAL45-R3':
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
