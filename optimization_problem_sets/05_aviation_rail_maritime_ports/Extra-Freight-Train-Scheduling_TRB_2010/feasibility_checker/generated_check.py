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
    n=len(a['target'])
    h=d['horizon']
    y,depart,deviation=(s[key] for key in ('selected','departure','deviation'))
    require(y.shape in ((4*n,),(n,4)) and deviation.shape==y.shape and depart.shape==y.shape+(6,), 'Four freight routes and six padded departures per request')
    require(np.all((y==0)|(y==1)) and np.all((depart>=0)&(depart<=h)&(depart==np.rint(depart))), 'Invalid train or minutes')
    y=y.reshape(n,4).astype(int)
    depart=depart.reshape(n,4,6).astype(np.int64)
    deviation=deviation.reshape(n,4).astype(float)
    require((y.sum(axis=1)<=1).all() and (depart[y==0]==0).all(), 'Select at most one route per train')
    require(((np.abs(depart[:,:,0]-a['target'][:,None]*y)<=deviation)&(deviation<=a['flex'][:,None]*y)).all(), 'Invalid shift')
    visits={}
    def add(edge,t,run,direction):
        visits.setdefault(edge,[]).append((t,t+run,direction))
    for edge,t,v in zip(a['passenger_edge'],a['passenger_time'],a['passenger_east']):
        add(edge,t,a['travel'][edge],v)
    value=0.
    for i,j in np.argwhere(y):
        if j<2:
            track=a['track'][i,j]
            run=a['freight_run'][i,j]
            dwell=a['dwell'][i,j]
            extra=a['extra'][i,j]
        else:
            name='detour' if j==2 else 'loop'
            track,run,dwell,extra=(a[name+suffix][i] for suffix in ('','_run','_dwell','_extra'))
        east=a['loop_east'][i] if j==3 else np.repeat(a['east'][i],len(track))
        ts=depart[i,j,:len(track)]
        require((depart[i,j,len(track):]==0).all() and (ts+run<=h).all(), 'Departure outside horizon or nonzero padding')
        waiting=np.diff(ts)-run[:-1]-dwell
        require(((waiting>=0)&(waiting<=extra)).all(), 'Invalid dwell')
        for visit in zip(track,ts,run,east):add(*visit)
        value+=a['profit'][i]-(run.sum()-a['ideal_run'][i])*a['route_price'][i]-waiting.sum()*a['wait_price'][i]-a['shift_price'][i]*deviation[i,j]
    for edge,events in visits.items():
        previous={}
        for t,end,v in sorted(events):
            if v in previous:
                dep,arr=previous[v]
                require(t-dep>=a['departure_gap'][edge] and end-arr>=a['arrival_gap'][edge], 'Departure or arrival separation')
            if 1-v in previous:
                require(t>=previous[1-v][1]+a['opposing_gap'][edge], 'Opposing service conflict')
            previous[v]=t,end
    return result(value)
