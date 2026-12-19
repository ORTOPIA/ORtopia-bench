"""P0270 registered large-instance feasibility checks."""

import numpy as np

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    B,K,S,P=(d[key] for key in ('buses','trips','stops','new'))
    N=B*K;allp=len(a['org'])
    trip,group,active,A,D,pick,drop=(s[k] for k in ('trip','group','active','arrive','depart','pickup','drop'))
    if (tuple(z.shape for z in (trip,group,active,A,D,pick,drop))!=((allp,),(allp,),(N,),(N,S),(N,S),(allp,),(allp,))
            or not np.issubdtype(group.dtype,np.integer) or not np.issubdtype(trip.dtype,np.integer)
            or not np.array_equal(np.sort(group),np.arange(allp)) or np.any((trip<0)|(trip>=N))
            or any(not np.isfinite(val).all() for val in s.values())):
        return dict(passed=False,objective=0.)
    peak=float(max(s['binary_error']))
    def le(v):
        nonlocal peak
        peak=max(peak,float(np.max(v,initial=0.)))
    def eq(v):le(abs(v))
    for z in (active,A,D,pick,drop):le(-z)
    for z in (A,D,pick,drop):le(z-d['big_m'])
    le(active-1);eq(active-np.rint(active));le(1-active[trip])
    mapping=np.empty(allp,dtype=int);mapping[group]=trip
    eq(mapping[P:]-a['old_bus']*K);eq(pick[P:]-a['historical'])
    now=d['current_time'];M=d['big_m']
    le(now-drop[P:]);le(a['want']-pick[:P])
    le(np.diff(active.reshape(B,K),axis=1))
    for t in range(N):
        b,k=divmod(t,K);state=a['state'][b];fresh=bool(k or state==0);start=0 if fresh else a['current'][b]
        dwell_start=start+int(not fresh and state==1)
        ix=np.flatnonzero(mapping==t);new=ix[ix<P]
        if fresh:
            le(active[t]-len(ix));le(now-M*(1-active[t])-A[t,0]);le(A[t,0]-now-d['departure_window']-M*(1-active[t]))
        else:
            eq(active[t]-1);le(start-a['org'][new])
        if not k and state==0:le(max(now,a['prev_end'][b]+d['turnaround'])-A[t,0])
        if k:le(D[t-1,-1]+d['turnaround']-A[t,0])
        on=np.bincount(a['org'][ix],weights=a['size'][ix],minlength=S)
        out=np.bincount(a['dest'][ix],weights=a['size'][ix],minlength=S)
        newon=np.bincount(a['org'][new],weights=a['size'][new],minlength=S)
        load=np.cumsum(on-out)
        le(load[start:]-a['capacity'][b]);le(-load);eq(load[-1])
        if not k and state==2:
            travel=A[t,start]-now;le(a['remaining'][b]/a['fast'][b]-travel);le(travel-a['remaining'][b]/a['slow'][b])
        if not k and state==1:
            prev=a['previous'][b];eq(A[t,start]-prev);le(now-D[t,start])
            le(prev+max(d['board_time']*on[start],d['alight_time']*out[start])-D[t,start]);le(D[t,start]-prev-d['max_dwell'])
        dwell=D[t,dwell_start:]-A[t,dwell_start:]
        le(d['board_time']*newon[dwell_start:]-dwell);le(d['alight_time']*out[dwell_start:]-dwell)
        le(dwell-d['max_dwell']);le(dwell-M*(newon+out)[dwell_start:])
        gaps=A[t,start+1:]-D[t,start:-1]
        le(a['distance'][start:]/a['fast'][b]-gaps);le(gaps-a['distance'][start:]/a['slow'][b])
        eq(pick[new]-A[t,a['org'][new]]);eq(drop[ix]-A[t,a['dest'][ix]])
    value=float(d['wait_weight']*a['size'][:P]@(pick[:P]-a['want'])+d['ride_weight']*a['size']@(drop-pick)+
                d['activation_weight']*np.repeat(a['fare'],K)@active)
    return dict(passed=bool(peak<=1e-5),max_violation=peak,objective=value)
