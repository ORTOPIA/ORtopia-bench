"""P0154 registered large-instance feasibility checks."""

import numpy as np

def conflicts(a):
    m=a['moving'];return [(s,s if m[s] else s+1) for s in range(len(m)) if m[s] or s+1<len(m) and not m[s+1]]

def verify(d,a,sol):
    rt=a['runtime'];n,S=rt.shape;dirs=a['direction'];kind=a['through'];e=sol['departure'];clock=sol['phase_seconds'];v=sol['entry_speed'];vc=sol['cruise'];order=sol['section_order'];i,j=np.triu_indices(n,1);keep=dirs[i]==dirs[j];i=i[keep];j=j[keep]
    if e.shape!=(n,) or clock.shape!=(2,n,S) or v.shape!=(n,S+1) or vc.shape!=rt.shape or order.shape!=(len(i),S) or e.dtype.kind not in 'iu' or clock.dtype.kind not in 'iu' or np.any((order!=0)&(order!=1)):return dict(passed=False,objective=0.)
    p,q=clock;start=np.column_stack((e,e[:,None]+np.cumsum(rt,axis=1)));errs=[];active=0;flags=[]
    def test(x):errs.append(float(np.max(x)))
    def exact(x):test(abs(x))
    test(-e);test(-clock);test(p+q-rt);exact(v[:,0]);exact(v[:,-1]);test(-v);test(-vc);test(vc-a['limit']);test(v[:,:-1]-vc);test(v[:,1:]-vc)
    test(vc-v[:,:-1]-p*d['max_accel']);test(vc-v[:,1:]-q*d['max_brake']);exact(.5*(v[:,:-1]+vc)*p+vc*(rt-p-q)+.5*(vc+v[:,1:])*q-a['length'])
    for g in np.unique(dirs):
        group=np.flatnonzero(dirs==g);rank=group[np.argsort(e[group])];gaps=np.diff(e[rank]);test(d['hmin']-gaps);test(gaps-d['hmax']);types=kind[rank].tolist()
        for r,t in enumerate(types):
            B=sum(types[r+1:r+3]);test((abs(B-int(r<len(types)-1))) if t==0 else B-1)
    for s in range(S):
        lead=np.where(order[:,s],i,j);rear=np.where(order[:,s],j,i);gap=start[rear,s]-start[lead,s]
        test(-gap if a['moving'][s] else rt[lead,s]+d['clearance']-gap)
    tolerance=1e-9;left=v[:,:-1];right=v[:,1:]
    flags=[left<=vc+tolerance,abs(left-vc)<=tolerance,left>=vc-tolerance,vc<=right+tolerance,abs(vc-right)<=tolerance,vc>=right-tolerance]
    for s,sp in conflicts(a):
        lead=np.where(order[:,sp],i,j);rear=np.where(order[:,sp],j,i);out=start[lead,sp+1];inside=(out>=start[rear,s])&(out<=start[rear,s+1]);active+=int(inside.sum())
        for first,second in [(0,3),(2,5),(1,4),(0,4),(1,5),(0,5)]:
            yes=inside&flags[first][rear,s]&flags[second][rear,s]
            if yes.any():test(np.maximum.reduce([left[rear,s],vc[rear,s],right[rear,s]])[yes]/d['emergency']+d['clearance']-(start[rear,s+1]-out)[yes])
    bound=rt.sum(axis=1).max()+(max(np.bincount(dirs))+1)*d['hmax'];test(start[:,-1]-bound);err=max(0.,*errs)
    return dict(passed=bool(np.all(np.isfinite(errs)) and err<1.e-5),objective=float(start[:,-1].sum()),maximum_violation=err,active_braking_conflicts=active,
                nonzero_intermediate_section_speeds=int((v[:,1:-1]>1e-6).sum()),distinct_origin_headways=int(len(np.unique(np.concatenate([np.diff(np.sort(e[dirs==g])) for g in np.unique(dirs)])))))
