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
    return {"passed": True, "category": "verified", "scope": "empirical decision constraints",
            "optimality_checked": False, "value": score}


import hashlib
import gzip
import io
import numpy as np

def evaluate(d,sol,DATA_DIR):
    n,m=d['N'],d['I']
    if sol.get('u_w_encoding')!='u[j,i]=z[j]*x[i]; w[j,i]=(1-z[j])*x[i]':
        raise ValueError("Use the perspective split encoding")
    def vector(name,k):
        v=sol[name]
        assert len(v)==k and all(type(q) is int and abs(q)<10**12 for q in v)
        return np.array(v,dtype=np.int64)
    x=vector("x_units",m)
    z=vector("z",n)
    s=vector("s_units",n)
    y=vector("y_units",n)
    gamma=sol["gamma_units"]
    assert type(gamma) is int and 0<=gamma<10**12
    assert x.min()>=d["ell1_units"] and int(x.sum())<=d["B_units"]
    assert z.min()>=0 and z.max()<=1 and s.min()>=0 and y.max()<=0 and np.all(y+gamma<=s)
    en,ed=d["epsilon_numerator"],d["epsilon_denominator"]
    assert n-int(z.sum())<=n*en//ed-int(d["theta_units"]>0)
    assert n*(ed*d["theta_units"]-en*gamma)<=ed*int(y.sum())
    source=DATA_DIR/"training.npy.gz"
    with gzip.open(source,"rb") as f:
        b=f.read(n*m*4+4096)
    if hashlib.sha256(b).hexdigest()!=d['training_sha256']:
        raise FileNotFoundError("The registered training.npy.gz is required")
    obs=np.load(io.BytesIO(b),allow_pickle=False)
    assert obs.shape==(n,m) and obs.dtype.kind=='i'
    for start in range(0,n,1000):
        sl=slice(start,start+1000)
        assert np.all(s[sl,None]<=z[sl,None]*(x-obs[sl]))
    return int(x.sum())
