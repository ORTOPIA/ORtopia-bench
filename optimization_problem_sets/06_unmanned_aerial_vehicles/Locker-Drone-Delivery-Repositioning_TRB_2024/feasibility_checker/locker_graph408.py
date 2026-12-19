"""P0408 registered large-instance feasibility checks."""

import numpy as np

def verify(d,a,s):
    legs=s['legs'];times=s['times'];tasks=a['tasks'];n=len(a['xy'])
    parked=np.zeros(n,dtype='i4');parked[0]=2;location=[0,0]
    seen=np.zeros(len(tasks),dtype=bool);clock=0.;objective=0
    if times.shape!=(len(legs),2) or not np.all(np.isfinite(times)):return dict(passed=False,objective=0.)
    for (drone,i,j,t),stamp in zip(legs,times):
        if not (drone in (0,1) and 0<=i<n and 0<=j<n and i!=j and location[drone]==i and parked[j]<a['capacity'][j]):
            return dict(passed=False,objective=0.)
        if t>=0:
            if t>=len(tasks) or seen[t] or tuple(tasks[t])!=(i,j):return dict(passed=False,objective=0.)
            seen[t]=True;load=d['loading_seconds'];release=a['release'][t]
        else:
            if t!=-1:return dict(passed=False,objective=0.)
            load=release=0
        delta=a['xy'][i]-a['xy'][j]
        distance=int(np.ceil(np.linalg.norm(delta)/d['coordinate_divisor']))
        ready=max(clock,release);clock=ready+2*load+distance/d['speed_mps']
        if max(abs(stamp[0]-ready),abs(stamp[1]-clock))>1e-5:return dict(passed=False,objective=0.)
        if t<0:objective+=distance
        parked[i]-=1;parked[j]+=1;location[drone]=j
    return dict(passed=bool(np.all(seen)),objective=float(objective),scheduled_legs=len(legs),served_tasks=int(seen.sum()))
