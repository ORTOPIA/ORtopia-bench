"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'I012') != 'I012':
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
    return {"passed": True, "category": "verified", "scope": "depot routes, load cuts, time windows and energy",
            "optimality_checked": False, "value": score}


def evaluate(d,s):
    nodes=d['nodes']
    sink=len(nodes)-1
    service=s.get("service_seconds",0)
    assert type(service) is int and service in (0,600)
    routes=s['routes']
    assert len(routes)<=d['K'] and all(routes)
    assert all(type(i) is int for route in routes for i in route)
    assert sorted(i for route in routes for i in route)==list(range(1,sink))
    arc={(e['i'],e['j']):e for e in d['edges']}
    used=set()
    total=0
    for route in routes:
        # An explicit depot tour per truck plus capacity of every tour implies
        # every subset load cut, including non-contiguous subsets.
        assert sum(nodes[i]['volume_cm3'] for i in route)<=d['Q_cm3']
        clock=nodes[0]['window_s'][0]
        for i,j in zip([0]+route,route+[sink]):
            e=arc[i,j];used.add((i,j))
            lo,hi=nodes[j]['window_s']
            clock=max(lo,clock+(service if i else 0)+e['time_s'])
            assert clock<=hi
            total+=e['energy_j']
    if 'x' in s:
        assert s['x']==[int((e['i'],e['j']) in used)for e in d['edges']]
    if 't_s' in s or 'w_s' in s:
        t,w=s['t_s'],s['w_s']
        assert len(t)==len(nodes) and len(w)==sink
        assert all(a['window_s'][0]<=v<=a['window_s'][1] for v,a in zip(t,nodes))
        assert w[0]>=0 and all(a>=service for a in w[1:])
        for (i,j),e in arc.items():
            assert t[i]+w[i]+e['time_s']<=t[j]+(0 if (i,j) in used else e['M_s'])
    return total
