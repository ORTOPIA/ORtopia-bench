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
    from trajectory476 import wave_flags
    a=dict(a)
    w,t,c=d['scenarios'],d['periods'],d['common_periods']
    u=s['control'].astype(float)
    require(set(s)<={'control','exact_double_scenario_sum'} and u.shape==(w,t), 'Expected a full speed policy')
    require(np.all((u>=0)&(u<=d['legal_speed'])) and np.all(u[:,:c]==u[0,:c]), 'Speed or common-control violation')
    mass=a['count_mass'].astype(np.int64)
    m,n=map(int,d['chance_level'].split('/'))
    require(n==mass.sum() and 0<m<=n, 'Invalid chance constraint')
    position=np.zeros(w)
    count=a['count'].astype(np.int64)
    total=0.
    for k in range(t):
        phase=(d['delta_t']*(k+1)+a['phase'])%a['period']
        jam,release=wave_flags(position[:,None,None],phase[:,:,None],a['red'][:,:,None],a['period'][:,:,None],count,a['light'][None,:,None])
        speed=u[:,k]
        stop=((jam@mass)>n-m).any(axis=1)
        go=((release@mass)>n-m).any(axis=1)
        require(np.all(speed[stop]==0) and np.all(speed[go]==d['critical_speed']), 'Conditional traffic chance constraint')
        ref=int(a['reference'][k])
        total+=np.sum(int(a['Q'][k])*((position-ref)**2-ref**2)+int(a['R'][k])*speed**2)
        if k<t-1:position+=d['delta_t']*speed
    require(np.all(u[:,-1]==0) and np.all(abs(position-d['destination'])<d['terminal_epsilon']), 'Strict terminal constraint')
    if 'exact_double_scenario_sum' in s:
        require(s['exact_double_scenario_sum'].size==1 and s['exact_double_scenario_sum'].item()==total,'Scenario cost mismatch')
    return result(total/(2*w))
