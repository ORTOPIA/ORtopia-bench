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
        value = evaluate(model, decisions, instance.parent)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (FileNotFoundError) as exc:
        return {"passed": None, "category": "missing_artifact", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "binary partition projection and exact graph objective",
            "optimality_checked": False, "value": score}


import gzip
import io
import hashlib

def evaluate(d,s,folder):
    x=s['x']
    assert len(x)==len(d['vertex_ids'])==d['vertices']
    if not all(type(i) is int and i in (0,1) for i in x):
        raise FileNotFoundError("This projection checks binary partitions. Other representations require the full linearized rows.")
    graph=(folder/'ca-AstroPh.txt.gz').read_bytes()
    if hashlib.sha256(graph).hexdigest()!=d['source_sha256']:
        raise FileNotFoundError("The registered graph archive is required")
    group=dict(zip(d['vertex_ids'],x))
    edges=set()
    for line in gzip.decompress(graph).splitlines():
        if line and not line.startswith(b'#'):
            i,j=map(int,line.split())
            edges.add((min(i,j),max(i,j)))
    m=len(edges)
    assert m==d['edges']
    volume=sum(q*deg for q,deg in zip(x,d['degrees']))
    cut=sum(group[i]!=group[j] for i,j in edges)
    return (volume-m)**2-m*m+2*m*cut
