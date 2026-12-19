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
    from importlib.util import spec_from_file_location, module_from_spec
    from pathlib import Path
    spec = spec_from_file_location("instance_model", Path(__file__).resolve().parents[1] / "generator.py")
    generator = module_from_spec(spec)
    spec.loader.exec_module(generator)
    a=dict(a)
    earliest=a['earliest_arrival_ticks']
    lanes,when,theta=(s[key] for key in ('lanes','arrivals','theta'))
    tol=1e-7
    require(lanes.shape==when.shape==earliest.shape and theta.shape==(8,), 'Invalid forecast or phase dimensions')
    require(np.all((lanes==0)|(lanes==1)) and (when>=earliest-tol).all(), 'Infeasible lane or arrival')
    theta=theta.astype(float)
    when=when.astype(float)
    require(((theta>=d['min_duration_ticks']-tol)&(theta<=d['max_duration_ticks']+tol)).all(), 'Duration bounds')
    require((abs(np.ptp(theta.reshape(4,2).sum(axis=1).reshape(2,2),axis=0))<=tol).all(), 'Signal barriers')
    phase=np.asarray(d['phase_for_lane'])-1
    start=np.asarray([theta[i//4*4:i].sum() for i in range(8)])
    cycle=theta[:4].sum()
    g,n=lanes.shape
    rows=np.arange(g)
    movable,gap=generator.geometry(d,a)
    switched=lanes!=a['home']
    require(not (switched&~movable).any(), 'Unsafe movement')
    changes=rows[:,None]*(2*n+2)+gap
    require(len(np.unique(changes[switched]))==int(switched.sum()), 'Duplicate movement into receiving gap')
    h=a['headway']
    last=np.full((g,2),-np.inf)
    queue=np.zeros((g,2))
    for col in range(n):
        lane=lanes[:,col].astype(int)
        p=phase[rows%4,lane]
        green=(p==0)|(p==4)
        time=when[:,col]
        require((time+tol>=last[rows,lane]+h).all(), 'Insufficient vehicle headway')
        late=green&(time>theta[p]-d['lost_time_ticks']+tol)
        delay=queue[rows,lane]*h
        require(not np.any(late&(time+tol<cycle+delay)), 'Next green missed')
        require(not np.any(~green&((time+tol<start[p]+delay)|(time>start[p]+theta[p]+tol))), 'Phase violation')
        queue[rows,lane]+=late|~green
        last[rows,lane]=time
    return result((when-earliest).sum()/(d['ticks_per_second']*d['scenarios'])+switched.sum()/d['scenarios'])
