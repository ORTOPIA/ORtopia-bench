"""Independent primal checks for the registered empirical instance."""
import json
import math
import hashlib
import os
from pathlib import Path
from fractions import Fraction
from collections import Counter


def attachment(d, key):
    root = os.environ.get("ORTOPIA_EMPIRICAL_DIR")
    if not root:
        raise MissingObservations(f"Provide --empirical-dir containing {key}.json")
    buf = (Path(root) / (key + ".json")).read_bytes()
    if hashlib.sha256(buf).hexdigest() != d[key + "_sha256"]:
        raise MissingObservations(f"Incorrect registered {key}.json digest")
    return buf


class MissingObservations(Exception):
    pass


def require(ok,reason):
    if not ok:
        raise ValueError(reason)

def size(d):
    return len(d['schedule'])

def verify_schedule(d,x):
    prior={}
    used=Counter()
    ramps=0
    import datetime
    buf=attachment(d, 'holdout')

    hold=json.loads(buf)
    days={t:datetime.date.fromisoformat(t).toordinal()for rows in hold.values()for t,v in rows}
    cost=Fraction()
    for i,(store,day,weekday) in enumerate(d['schedule']):
        if store in prior:
            require(abs(x[i]-x[prior[store]])<=d['ramp_ticks'],f'service ramp at {i}')
            ramps+=1
        prior[store]=i
        used[day]+=x[i]
        num=den=0
        for other,v in hold[str(store)]:
            dist=abs(days[other]-days[day])
            w=(1+2*(dist%7==0))*(100-dist)
            num+=w*(d['short']*max(v-x[i],0)+d['over']*max(x[i]-v,0))
            den+=w
        require(den>0,'empty holdout')
        cost+=Fraction(num,den)
    for day,limit in d['capacity_ticks'].items():
        require(used[day]<=limit,'daily dispatch '+day)
    for group,limit in d['rolling']:
        require(sum(used[t] for t in group)<=limit,'rolling dispatch '+group[0])
    return float(cost/(size(d)*d['ticks_per_unit'])),dict(service_ramp=ramps,daily_dispatch=len(used),five_service_dates=len(d["rolling"]))

def evaluate(d,x):
    require(type(x) is list and len(x) == size(d), "Decision vector length")
    require(all(type(v) is int and 0 <= v <= d["max_tick"] for v in x), "Integer decision range")
    value, _ = verify_schedule(d, x)
    return value



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0535-FRN783-COUPLED-STORE-CALENDAR-v2') != 'P0535-FRN783-COUPLED-STORE-CALENDAR-v2':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, list) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions list"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (MissingObservations, OSError) as exc:
        return {"passed": None, "category": "missing_empirical_data", "reason": str(exc)[:300]}
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "Inventory schedule and registered holdout cost",
            "optimality_checked": False, "value": score}
