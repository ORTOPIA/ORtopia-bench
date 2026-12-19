"""P0063 registered large-instance feasibility checks."""

import numpy as np

def movements(h):
    return np.asarray([(k,l,s) for k in range(h) for l in range(h) for s in range(1 if k==l else 2)],dtype='i4').T

def verify(d,a,sol):
    n,h=a['quote'].shape; k,l,s=movements(h); off=k!=l
    raw=sol['assignment']
    if raw.shape!=(n,) or not np.all((raw>=0)&(raw<h)&(raw==np.rint(raw))):return dict(passed=False)
    if sol['flow'].shape!=(n,len(k)) or sol['service'].shape!=(int(off.sum()),) or not np.all(np.isin(sol['service'],[0,1])):
        return dict(passed=False)
    x=raw.astype('i4'); z=sol['service']; y=sol['flow']; volume=a['volume']
    if np.any((x<0)|(x>=h)):return dict(passed=False,objective=0.)
    opened=x[:h]==np.arange(h); out=volume.sum(axis=1)
    ok=bool(np.all(opened[x]) and y.min()>=-1e-5)
    used=np.bincount(x,weights=out,minlength=h)
    ok=ok and np.all(used<=a['hub_capacity']*opened+1e-5)
    for j in range(h):
        ok=ok and np.allclose(y[:,k==j].sum(axis=1),(x==j)*out,atol=1e-5,rtol=0)
        into=(volume*(x[a['dest']]==j)).sum(axis=1)
        ok=ok and np.allclose(y[:,l==j].sum(axis=1),into,atol=1e-5,rtol=0)
    ok=ok and np.all(y[:,off].sum(axis=0)<=a['transport_capacity'][k[off],l[off],s[off]]*z+1e-5)
    demand=opened[k[off][::2]] & opened[l[off][::2]]
    ok=ok and np.all(~demand|np.any(z.reshape(-1,2),axis=1))
    value=a['opening']@opened+a['quote'][np.arange(n),x].sum()+a['fixed'][k[off],l[off],s[off]]@z
    value+=a['unit'][k,l,s]@y.sum(axis=0)
    return dict(passed=bool(ok),objective=float(value),open_hubs=int(opened.sum()),enabled_services=int(z.sum()))
