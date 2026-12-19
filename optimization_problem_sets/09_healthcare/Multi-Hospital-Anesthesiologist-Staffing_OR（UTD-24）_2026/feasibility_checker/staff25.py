"""P0025 registered large-instance feasibility checks."""

from itertools import combinations, product
import numpy as np

def demand_set(mean):
    n=len(mean);values=[mean.copy()]
    for size in (1,2):
        for chosen in combinations(range(n),size):
            for change in product((-1,1),repeat=size):
                d=mean.copy();d[list(chosen)]+=change;values.append(d)
    return np.asarray(values)

def limits(d,a):
    demand=demand_set(a['mean'])
    return d['beta_low']*demand+a['low_offset'],d['beta_high']*demand+a['high_offset']

def verify(d,a,s):
    I,S=a['eligible'].shape;low,high=limits(d,a);N=len(low)
    x=np.unpackbits(s['regular'],count=I*S).reshape(I,S);p=np.unpackbits(s['standby'],count=I)
    q=np.unpackbits(s['called'],count=N*I*S).reshape(N,I,S);pre,suc=a['precedence'].T
    H=x.sum(axis=0)*d['regular_hours']+q.sum(axis=1)*d['call_hours']
    loss=np.maximum(d['overtime']*(high-H),d['idle']*(H-low))
    count=q.sum(axis=(1,2))
    cost=(loss.sum(axis=1)+d['called_cost']*count+d['standby_cost']*(p.sum()-count)).max()
    w=float(s['worst']);ok=np.all(x<=a['eligible']) and np.all(p+x.sum(axis=1)<=1) and np.all(p[suc]<=p[pre])
    ok &= bool(np.all(q<=p[None,:,None]) and np.all(q.sum(axis=2)<=1) and np.all(q[:,suc,:]<=q[:,pre,:]) and w>=cost-2e-5)
    return dict(passed=bool(ok),objective=w,physical_worst_case=float(cost))
