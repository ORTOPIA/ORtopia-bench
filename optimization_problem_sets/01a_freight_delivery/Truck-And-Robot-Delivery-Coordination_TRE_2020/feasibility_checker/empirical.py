"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'I014') != 'I014':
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
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}


from fractions import Fraction
from decimal import Decimal,localcontext
from collections import Counter

def evaluate(inst,sol):
    nodes=inst['nodes']
    n=len(nodes)-1
    svc=Fraction(sum(r['planned_service_seconds'] for r in nodes[1:]),n)
    assert svc==Fraction(**inst['service_seconds'])
    assert inst['robot_capacity_parcels']==1 and all(Decimal(inst[k]).is_finite() and Decimal(inst[k])>0 for k in ('truck_kmh','robot_kmh','load_seconds','unload_seconds'))
    ops=sol['operations']
    served=Counter()
    starts=set()
    assert ops and ops[0]['start']==0
    for i,o in enumerate(ops):
        start,end,H,R=o['start'],o['end'],o['truck_internal'],o['robot']
        assert start not in starts and end==ops[(i+1)%len(ops)]['start']
        assert all(type(j) is int and 0<=j<=n for j in [start,end]+H+R)
        assert len(R)<=1 and set(H+R).isdisjoint({0,start,end})
        assert start!=end or start==0
        starts.add(start)
        served.update(H+R)
        if end:served[end]+=1
    assert served==Counter(range(1,n+1))
    # One closed ordered walk covering every endpoint satisfies every connectivity cut.
    with localcontext() as ctx:
        ctx.prec=86
        def elapsed(seq,speed):
            dist=Decimal(0)
            for i,j in zip(seq,seq[1:]):
                rad=(nodes[i]['x_mm']-nodes[j]['x_mm'])**2+(nodes[i]['y_mm']-nodes[j]['y_mm'])**2
                dist+=Decimal(rad).sqrt()/Decimal(speed)
            return dist
        witness=Decimal(0)
        ds=Decimal(svc.numerator)/Decimal(svc.denominator)
        for o in ops:
            s,e,H,R=o['start'],o['end'],o['truck_internal'],o['robot']
            T=elapsed([s]+H+[e],Decimal(inst['truck_kmh'])*1000000/3600)+ds*(len(H)+int(e>0))
            B=(elapsed([s]+R+[e],Decimal(inst['robot_kmh'])*1000000/3600)+ds+inst['load_seconds']+inst['unload_seconds']) if R else Decimal(0)
            witness+=max(T,B)
        return witness
