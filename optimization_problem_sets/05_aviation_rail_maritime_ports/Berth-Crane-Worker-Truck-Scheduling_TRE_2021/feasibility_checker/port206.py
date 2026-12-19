"""P0206 registered large-instance feasibility checks."""

import numpy as np

def verify(d,arch,s):
    a=dict(arch) if hasattr(arch,'files') else arch
    K,P,T,G,I=(d[x] for x in ('ships','sections','slots','cranes','workers'));H=a['length'];eta=d['max_flow']
    b,ts,tc,rpos,cg,cp,ct,wi,wg,wt,trucks,rate=[s[k] for k in ('berth','start','finish','crane_position','work_crane','work_bay','work_slot','worker','worker_crane','worker_slot','trucks','rate')]
    if (any(v.shape!=(K,) for v in (b,ts,tc)) or any(v.shape!=(G,T) for v in (rpos,trucks,rate))
            or not len(cg)==len(cp)==len(ct) or not len(wi)==len(wg)==len(wt) or not all(np.isfinite(v).all() for v in s.values())
            or any(not np.issubdtype(v.dtype,np.integer) or np.any((v<0)|(v>=bound)) for v,bound in ((cg,G),(cp,P),(ct,T),(wi,I),(wg,G),(wt,T)))):
        return dict(passed=False,objective=0.)
    peak=float(max(s['integer_error']))
    def bad(v):
        nonlocal peak
        peak=max(peak,float(np.max(v,initial=0.)))
    for v in (b,ts,tc,rpos):bad(abs(v-np.rint(v)))
    b=np.rint(b).astype(int);ts=np.rint(ts).astype(int);tc=np.rint(tc).astype(int);pos=np.rint(rpos).astype(int)
    if np.any((b<1)|(b>P-H)|(ts<a['release'])|(tc<=ts)|(tc>T+1)) or np.any((pos<1)|(pos>P)):
        return dict(passed=False,objective=0.)
    if np.any(pos[1:]<=pos[:-1]) or np.any(pos[cg,ct]!=cp+1):
        return dict(passed=False,objective=0.,reason='wrong crane positions')
    for k in range(K):
        clash=(b[:k]+H[:k]>b[k])&(b[k]+H[k]>b[:k])&(tc[:k]+1>ts[k])&(tc[k]+1>ts[:k])
        if np.any(clash):return dict(passed=False,objective=0.,reason='ordered vessel exclusion')
    active=np.zeros((G,T));workers=np.zeros((G,T));labor=np.zeros((G,T));used=np.zeros((I,T))
    np.add.at(active,(cg,ct),1.);np.add.at(workers,(wg,wt),1.);np.add.at(labor,(wg,wt),a['efficiency'][wi]);np.add.at(used,(wi,wt),1.)
    bad(active-1);bad(used-a['staff_available']);bad(workers-active*a['crane_limit']);bad(active-workers)
    bad(active-trucks);bad(trucks-active*d['max_trucks']);bad(trucks.sum(axis=0)-a['truck_supply'])
    bad(-rate);bad(rate-labor);bad(rate-trucks*d['truck_rate']);bad(rate-eta)
    ground=np.zeros((P,T));activity=np.zeros((P,T));np.add.at(ground,(cp,ct),rate[cg,ct]);np.add.at(activity,(cp,ct),1)
    total=np.zeros(P);done=np.zeros((P,T))
    for k in range(K):
        section=slice(b[k]-1,b[k]-1+H[k]);slot=slice(ts[k]-1,tc[k]-1)
        qty=a['work'][k,:H[k]];handled=ground[section,slot]
        before=ground[section,ts[k]-1:min(tc[k]-1,T-1)]
        bad(qty-handled.sum(axis=1));bad(before.sum(axis=1)-qty)
        total[section]+=qty;done[section,slot]+=handled
    remaining=total[:,None]-np.c_[np.zeros(P),np.cumsum(done[:,:-1],axis=1)]
    bad(activity-remaining)
    return dict(passed=bool(peak<=1e-5),objective=float(tc.sum()),max_violation=peak)
