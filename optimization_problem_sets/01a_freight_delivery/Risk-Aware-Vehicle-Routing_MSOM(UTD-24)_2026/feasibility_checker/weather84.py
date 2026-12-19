"""P0084 registered large-instance feasibility checks."""

import numpy as np

def verify(d,archive,s):
    a=dict(archive) if hasattr(archive,'files') else archive
    n,k,t=d['customers'],d['vehicles'],d['scenarios']
    truck,left,right,u=(s[key] for key in ('truck','tail','head','u'))
    if (u.shape!=(k,t) or not np.isfinite(u).all() or not np.isfinite(s['binary_error']).all() or
            max(s['binary_error'])>1e-5 or not len(truck)==len(left)==len(right) or
            any(v.ndim!=1 or not np.issubdtype(v.dtype,np.integer) for v in (truck,left,right)) or
            any(np.any((v<0)|(v>n)) for v in (left,right)) or np.any((truck<0)|(truck>=k)) or np.any(left==right)):
        return dict(passed=False,objective=0.)
    # Published instances use 16 district/direction shocks. The new sampler
    # attaches an independent residual to each directed non-diagonal edge.
    shape = a["severity"].shape
    if shape not in ((t,16),(t,(n+1)*n)):
        raise ValueError("Unexpected scenario/edge counts")
    individual = shape[1] == (n+1)*n
    seen=set()
    lengths=[]
    value=np.empty((k,t))
    for vehicle in range(k):
        selected=truck==vehicle
        source,target=left[selected],right[selected]
        succ=dict(zip(source.tolist(),target.tolist()))
        order=[]
        now=0
        while now in succ:
            now=succ.pop(now)
            if now==0:
                break
            if now in seen:
                return dict(passed=False,objective=0.,reason='duplicate customer')
            seen.add(now)
            order.append(now)
        if (now!=0 or succ or len(source)!=len(order)+bool(order) or
                sum(a['demand'][z-1] for z in order)>d['capacity']):
            return dict(passed=False,objective=0.,reason='invalid depot tour or capacity')
        lengths.append(len(order))
        affine=np.array(a['intercept']-d['tau'],copy=True)
        for i,j in zip(source,target):
            dx,dy=a['xy'][j]-a['xy'][i]
            direction=int(dx<0) if abs(dx)>=abs(dy) else 2+int(dy<0)
            district=int(a['xy'][i,0]>=.5)+2*int(a['xy'][i,1]>=.5)
            bucket = int(i)*n + int(j) - int(j>i) if individual else 4*district+direction
            affine+=(np.hypot(dx,dy)+a['handling'][j])*a['severity'][:,bucket]
        value[vehicle]=np.maximum(affine,0.)
    err=float(np.max(abs(value-u)))
    return dict(passed=bool(len(seen)==n and not any(np.diff(lengths)>0) and err<=1e-5),
                objective=float(value.sum()*d['rho']/(t+1)),max_violation=err)
