"""P0213 registered large-instance feasibility checks."""

import numpy as np

def primitives(d,a):
    f,t=a['f'],a['t'];ep=a['terminal'];res=np.flatnonzero(a['is_res']);pipe=np.flatnonzero(a['is_res']==0)
    return f,t,ep,res,pipe

def verify(d,a,s):
    p=np.asarray(s['pressure']);q=np.asarray(s['injection']);x=np.asarray(s['flow']);f,t,ep,R,P=primitives(d,a)
    if any(z.shape!=shape or not np.isfinite(z).all() for z,shape in [(p,(d['nodes'],)),(q,(len(ep),)),(x,(len(f),))]):return dict(passed=False,objective=0.)
    bal=np.bincount(f,weights=x,minlength=len(p))-np.bincount(t,weights=x,minlength=len(p));bal[ep]-=q
    dp=p[f[R]]-p[t[R]];loss=a['loss']*x*abs(x)
    checks=[abs(bal),a['pmin']-p,p-a['pmax'],abs(x)-a['capacity'],a['qmin']-q,q-a['qmax'],abs(a['c1'][P]*p[f[P]]**2-p[t[P]]**2-loss[P]),abs(p[f[R]]**2-p[t[R]]**2+dp*abs(dp)-2*loss[R])]
    err=max(float(v.max(initial=0)) for v in checks);sup=a['kind'][ep]>0
    parts=[a['wp']@(p-a['target_p'])**2,a['wq'][sup]@(q[sup]-a['target_q'][sup])**2,a['wq'][~sup]@(q[~sup]-a['target_q'][~sup])**2,a['injection_price']@q,a['flow_price']@(x*x)]
    return dict(passed=bool(err<2e-5),objective=float(sum(parts)),maximum_violation=err,five_objective_components=list(map(float,parts)),positive_flows=int(np.count_nonzero(x>1e-7)),negative_flows=int(np.count_nonzero(x< -1e-7)))
