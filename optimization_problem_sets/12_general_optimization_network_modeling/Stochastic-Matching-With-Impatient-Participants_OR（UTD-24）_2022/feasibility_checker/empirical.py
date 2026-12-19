"""Feasibility checks for the registered empirical instance."""
import json
import math


def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0059-STOCKPORT-CHESTERGATE-20') != 'P0059-STOCKPORT-CHESTERGATE-20':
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
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "greedy matching policy and stationary rate enclosure",
            "optimality_checked": False, "value": score}


from fractions import Fraction as F
def evaluate(d,s):
    if s.get("policy")!="At every event match min(taxis,parties) cross-type pairs, no same-type pairs." or s.get("signed_state")!="taxis minus parties":
        raise FileNotFoundError("The submitted policy needs a separate transition model")
    K=s["cutoff_per_side"]
    assert type(K) is int and 1<=K<=2048
    a,b=map(F,d["arrival_rates"])
    mu,nu=map(F,d["patience_hazards"])
    assert d["empty_initial_pool"] and min(a,b,mu,nu)>0 and d["match_rewards"]==[[0,1],[1,0]]
    # A positive signed queue contains only taxis, a negative one only parties.
    # Balance both birth/death chains and bound their unenumerated tails.
    def moments(arrival,other,hazard):
        w=F(1)
        mass=first=F(0)
        for j in range(1,K+1):
            w*=arrival/(other+j*hazard)
            mass+=w
            first+=j*w
        q=arrival/(other+(K+1)*hazard)
        assert q<1, "Cutoff is too small to certify the tail"
        return mass,first,w*q/(1-q),w*(K*q/(1-q)+q/(1-q)**2)
    cp,ct,ce,cm=moments(a,b,mu)
    pp,pt,pe,pm=moments(b,a,nu)
    z=1+cp+pp
    lo=max(a-mu*(ct+cm)/z,b-nu*(pt+pm)/z)
    hi=min(a-mu*ct/(z+ce+pe),b-nu*pt/(z+ce+pe))
    assert 0<=lo<=hi<=min(a,b) and hi-lo<=F(1,10**12), "Rate bounds do not certify twelve decimal places"
    return (lo+hi)/2
