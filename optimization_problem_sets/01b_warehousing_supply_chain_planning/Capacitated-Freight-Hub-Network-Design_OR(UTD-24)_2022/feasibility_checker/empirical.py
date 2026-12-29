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
    return {"passed": True, "category": "verified", "scope": "empirical decision constraints",
            "optimality_checked": False, "value": score}


from collections import Counter
def evaluate(d,w):
    n=d['n'];M=d['flow_units_per_benchmark_unit']
    f,capacity=d['opening_cost_micro'],d['origin_flow_capacity_micro']
    W,D,limits=d['OD'],d['distance'],d['segment_upper_flow_micro']
    O,I=list(map(sum,W)),list(map(sum,zip(*W)))
    for field in ('x_ones','z_ones','y_positive_micro'):
        assert all(type(v) is int for row in w[field]for v in row)
    x=set(map(tuple,w['x_ones']));z=set(map(tuple,w['z_ones']));yr={tuple(row[:4]):row[4] for row in w['y_positive_micro']}
    assert len(x)==len(w['x_ones']) and len(z)==len(w['z_ones']) and len(yr)==len(w['y_positive_micro']) and w['omitted_values']==0
    assert all(0<=i<n and 0<=k<n for i,k in x)
    assert all(0<=k<n and 0<=l<n and 0<=s<4 for k,l,s in z)
    assert all(0<=i<n and 0<=k<n and 0<=l<n and 0<=s<4 and type(val) is int and val>0 for (i,k,l,s),val in yr.items())
    xrow=Counter(i for i,k in x);assert xrow==Counter(range(n)) # M2,M9
    assignment=dict(x);H={k for k in range(n) if (k,k) in x}
    assert set(assignment.values())<=H and [assignment[i] for i in range(n)]==w['assignment'] and sorted(H)==w['hubs']
    caps=Counter()
    for i,k in x:caps[k]+=O[i]
    assert all(caps[k]<=capacity[k]*int(k in H) for k in range(n)) # M3,M4
    out=Counter();inc=Counter();zs=Counter();edge=Counter()
    for k,l,s in z:zs[k,l]+=1
    for (i,k,l,s),val in yr.items():out[i,k]+=val;inc[i,l]+=val;edge[k,l,s]+=val
    for k in range(n):
     for l in range(n):
      if l==k:continue
      assert zs[k,l]>=int(k in H)+int(l in H)-1 # M5
      for s,U in enumerate(limits):assert edge[k,l,s]<=U*int((k,l,s) in z) # M8
    for i in range(n):
     dst=Counter()
     for j,v in enumerate(W[i]):dst[assignment[j]]+=v
     for k in range(n):
      assert out[i,k]==O[i]*int((i,k) in x) and inc[i,k]==dst[k] # M6,M7
    fix=5*M*sum(f[k] for k in H);spoke=sum(D[i][k]*(15*O[i]+10*I[i]) for i,k in x)
    from fractions import Fraction
    rates=list(map(Fraction,d['slope_fifths']))
    B=list(map(Fraction,d['intercept_flow_units']))
    assert len(rates)==len(B)==len(limits)==4 and rates[0]==5 and B[0]==0 and rates[-1]>0
    assert all(type(v)==int and v>0 for v in limits) and limits[-1]==sum(O)
    for t in (1,2,3):
        assert rates[t]<rates[t-1] and limits[t]>limits[t-1]
        assert (B[t]-B[t-1])*5*M==(rates[t-1]-rates[t])*limits[t-1]
    intercept=sum(D[k][l]*5*M*B[s] for k,l,s in z)
    transport=sum(rates[s]*D[k][l]*v for (i,k,l,s),v in yr.items())
    upper=fix+spoke+intercept+transport
    return upper/d['cost_ticks_per_benchmark_unit']
