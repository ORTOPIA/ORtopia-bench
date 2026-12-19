"""Feasibility checks for freshly generated instances."""

import math
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


def verify(d, a, s, instance, scratch):
    a=dict(a)
    frac=s['acceptance_fraction'].astype(float)
    T,J=a['prob'].shape
    compact=frac.shape==(T,J)
    require((compact or frac.ndim==1) and ((frac>=0)&(frac<=1)).all(), 'Invalid acceptance probabilities')
    # Compact policies condition on the current period and itinerary,
    # rejecting unavailable itineraries in every inventory state. Expanded
    # policies keep the original lexicographic reachable-state convention.
    state={tuple(a['capacity'].tolist()):1.}
    use=a['itinerary'].astype(int)
    offset=0
    revenue=0.
    for t in range(T):
        updated={}
        for key in sorted(state):
            mass=state[key]
            cap=np.asarray(key)
            choices=np.flatnonzero((use<=cap).all(axis=1))
            if compact:
                f=frac[t,choices]
            else:
                f=frac[offset:offset+len(choices)]
                require(len(f)==len(choices),'Truncated policy')
                offset+=len(f)
            prob=a['prob'][t,choices]
            b=a['fare_exponent'][t,choices]
            lo=a['lo'][t,choices]
            hi=a['hi'][t,choices]
            revenue+=mass*(prob@(lo*f+(hi-lo)*b/(b+1)*(1-(1-f)**(1+1/b))))
            updated[key]=updated.get(key,0.)+mass*(1-prob@f)
            for j,q in zip(choices,mass*prob*f):
                if compact and q==0:continue
                child=tuple((cap-use[j]).tolist())
                updated[child]=updated.get(child,0.)+q
        state=updated
    require((compact or offset==len(frac)) and abs(math.fsum(state.values())-1.)<1e-8,'Mismatched reachable-state policy')
    return result(revenue)
