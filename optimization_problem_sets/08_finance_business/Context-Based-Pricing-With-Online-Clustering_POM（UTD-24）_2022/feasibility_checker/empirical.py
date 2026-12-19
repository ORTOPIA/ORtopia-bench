"""Independent primal checks for the registered empirical instance."""
import json
import math
import numpy as np


def close(a,b,tol=1.e-7):
    a=float(a);b=float(b)
    assert math.isfinite(a) and math.isfinite(b) and abs(a-b)<=tol,(a,b,tol)


def evaluate(x,dec):
    T=x['T'];F=np.array(dec['F']);a=dec['prices']
    I=len(x['items']);S=x['controller_states']
    assert F.shape==(S,I,2)and F.dtype.kind=='i'and F.min()>=0 and F.max()<S
    lo=x['price_lower'];hi=x['price_upper']
    views=np.array([v['views']for v in x['items']]);z=np.array([v['context']for v in x['items']])
    assert views.sum()==T
    assert np.asarray(a['period_0']).shape == (I,)
    pieces=[(0,1,np.tile(a['period_0'],(S,1)))] + [(q['begin'],q['end_exclusive'],np.array(q['by_state']))for q in a['intervals']]
    expected=0
    for h in x['hypotheses']:
        a,b,c=np.array(x['component_parameters'])[h].T
        intercept=a+b*z
        assert c.max()<0
        t=0;v=np.zeros(S+1);v[0]=1
        for l,r,P in pieces:
            assert l==t<r and P.shape==(S,I)and P.min()>=lo and P.max()<=hi
            W=np.zeros((S+1,S+1));W[-1,-1]=1
            for s in range(S):
                sales=views/(T*(1+np.exp(-intercept-c*P[s])))
                W[s,-1]=sales@P[s]
                for q,mass in enumerate([views/T-sales,sales]):
                    np.add.at(W[s,:S],F[s,:,q],mass)
            assert np.max(abs(W[:S,:S].sum(axis=1)-1))<1.e-13
            v=v@np.linalg.matrix_power(W,r-l);t=r
        assert t==T
        close(v[:-1].sum(),1.,1.e-9);expected+=v[-1]
    value = expected/len(x['hypotheses'])
    if 'objective_value' in dec:
        close(value, dec['objective_value'], 2.e-6)
    return value



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0518-REAL45-R3') != 'P0518-REAL45-R3':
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
