"""P0409 registered large-instance feasibility checks."""

import numpy as np

def arcs(d,a,l):
    H=d['horizon'];Hs=d['service_end'];r=int(a['ride'][l]);u=int(a['turn'][l]);e=int(a['access'][l])
    # States 0..3 are up-origin, up-destination, down-origin, down-destination.
    # States 4 and 5 are the two depots. Kind 1/2 denotes the two services.
    templates=[(i,i,1,H,0) for i in range(4)]
    templates.extend([(0,1,r,Hs,1),(2,3,r,Hs,2),(1,2,u,H,0),(3,0,u,H,0),
                     (4,0,e,Hs,0),(5,2,e,Hs,0),(3,4,e,H,0),(1,5,e,H,0)])
    result=[]
    for src,dst,dur,stop,kind in templates:
        t=np.arange(min(stop,H+1-dur),dtype='i4')
        result.append(np.column_stack((np.full_like(t,src),np.full_like(t,dst),t,t+dur,np.full_like(t,kind))))
    return np.concatenate(result).T

def verify(d,a,s):
    H=d['horizon'];P=d['period'];K=a['target'].shape[1];r=s['allocation'];phi=s['deviation'];off=0
    ok=np.all(r>=0) and np.all(r.sum(axis=0)<=a['depot_capacity']) and np.min(phi)>=-1e-6
    reason = None
    if not ok:
        reason = ("Negative fleet allocation" if np.any(r<0) else "Depot fleet capacity exceeded"
                  if np.any(r.sum(axis=0)>a["depot_capacity"]) else "Negative deviation")
    physical_deviation=0
    for l in range(len(r)):
        data=arcs(d,a,l);used=s['arc'][off:off+data.shape[1]];off+=len(used)
        src,dst,start,end,kind=data[:,used]
        for st in range(4):
            at=np.bincount(start[src==st],minlength=H+1);into=np.bincount(end[dst==st],minlength=H+1);ok=ok and np.array_equal(at,into)
            if not ok and reason is None:reason=f"Line {l}, station {st}: flow conservation"
        for depot in range(2):
            outings=np.bincount(start[src==4+depot],minlength=H+1);returns=np.bincount(end[dst==4+depot],minlength=H+1)
            needed=np.cumsum(outings-returns);ok=ok and needed.max()<=r[l,depot] and needed[-1]==0
            if not ok and reason is None:reason=f"Line {l}, depot {depot}: availability or return count"
        for i in range(2):
            st=np.sort(start[kind==i+1]);arr=np.sort(end[kind==i+1])
            ok=ok and np.all(np.diff(st)>=a['headway'][l]) and np.all(np.diff(arr)>=a['headway'][l])
            if not ok and reason is None:reason=f"Line {l}, direction {i}: minimum headway"
            deviation=np.abs(np.bincount(st//P,minlength=K)-a['target'][l]);physical_deviation+=deviation.sum()
            ok=ok and np.all(phi[l,i]>=deviation-1e-5)
            if not ok and reason is None:reason=f"Line {l}, direction {i}: service count deviation understated by {float(np.max(deviation-phi[l,i])):.12g}"
    val=r.sum()*d['fleet_price']*d['fleet_weight']+phi.sum()*d['service_weight']
    return dict(passed=bool(ok and off==len(s['arc'])),physical_violation=bool(not ok and off==len(s["arc"])),
                reason=reason or ("Arc count mismatch" if off!=len(s["arc"]) else None),
                objective=float(val),fleet=int(r.sum()),service_count_absolute_deviation=int(physical_deviation))
