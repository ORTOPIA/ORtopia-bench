"""P0151 registered large-instance feasibility checks."""

import numpy as np

def arrivals(d, rates, t):
    length=d['period_length']
    return (rates * np.clip(np.asarray(t)[...,None] - length*np.arange(rates.shape[-1]), 0, length)).sum(axis=-1)

def verify(d,a,s):
    start=s['start'];formation=s['formation'];cum=s['boarded_total']
    tol=3e-5
    if (np.any(~np.isfinite(start)) or np.any(~np.isfinite(formation)) or np.any(~np.isfinite(cum))
            or np.max(np.abs(start-np.rint(start)))>tol or np.max(np.abs(formation-np.rint(formation)))>tol
            or start.min()<1.-tol or formation.min()<-tol or formation.max()>1.+tol):
        return dict(passed=False,objective=0.)
    t0=np.rint(start).astype(int);f=np.rint(formation).astype(int)
    dr=a['direction'];o=a['origin'];v=a['dest'];nk=len(dr);ns=a['duration'].shape[1]
    run=a['duration'][dr]+f[:,None]*a['extra'][dr]
    time=t0[:,None]+np.column_stack((np.zeros(nk,dtype=int),np.cumsum(run[:,:-1],axis=1)))
    ok=bool(np.max(time+run)<=d['horizon'])
    resources={}
    for i in range(nk):
        for e in range(ns):
            physical=e if dr[i]==0 else ns-2-e
            key=('shared',physical) if e<ns-1 and physical in a['single'] else (int(dr[i]),e)
            resources.setdefault(key,[]).append((time[i,e],time[i,e]+run[i,e]))
    for intervals in resources.values():
        seq=sorted(intervals)
        ok &= all(end+d['headway']<=nxt for (_,end),(nxt,_) in zip(seq,seq[1:]))
    objective=0.
    for b in (0,1):
        sequence=np.flatnonzero(dr==b);prev_total=np.zeros(len(o));last=None
        for i in sequence:
            if last is not None:
                ok &= bool(np.all(time[i,:-1]>=time[last,:-1]+1))
            earlier=sequence[t0[sequence]<t0[i]]
            inbound=np.flatnonzero(dr!=b)
            ready=time[inbound,-1]+d['decouple']*f[inbound]+d['turnaround']+d['couple']*f[i]
            available=a['initial'][b]-(1+f[earlier]).sum()+(1+f[inbound[ready<=t0[i]]]).sum()
            ok &= len(np.unique(t0[sequence]))==len(sequence) and 1+f[i]<=available
            arrivals_now=arrivals(d,a['rate'][b],time[i,o]+d['dwell'])
            boarded=cum[i]-prev_total
            ok &= bool(np.all(boarded>=-tol) and np.all(cum[i]<=arrivals_now+tol))
            delta=np.bincount(o,weights=boarded,minlength=ns)-np.bincount(v,weights=boarded,minlength=ns)
            loads=np.cumsum(delta)
            ok &= bool(np.all(loads>=-tol) and np.all(loads<=d['unit_capacity']*(1+f[i])+tol))
            objective+=np.sum(arrivals_now-cum[i]);prev_total=cum[i];last=i
    return dict(passed=bool(ok),objective=float(objective))
