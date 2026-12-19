"""P0414 registered large-instance feasibility checks."""

import numpy as np
from scipy.spatial.distance import cdist

def network(d,a):
    sites=a['site'];customers=a['customer'];q=a['demand'];I=len(sites);J=len(q)
    ds=cdist(sites,customers);dc=cdist(customers,customers)
    pairs=[];length=[]
    for i in range(I):
        # Triangle inequality gives a necessary bound on every consecutive
        # pair in a complete tour, even with customers before or after it.
        compatible=(ds[i,:,None]+dc+ds[i,None,:]<=d['length_limit'])&(q[:,None]+q[None,:]<=d['payload'])
        np.fill_diagonal(compatible,False)
        j,h=np.nonzero(compatible);pairs.append(np.column_stack((J*i+j,J*i+h)));length.append(dc[j,h])
    return ds,dc,np.vstack(pairs).astype('i4'),np.concatenate(length)

def verify(d,a,s):
    ds,dc,pair,_=network(d,a);I,J=ds.shape;q=a['demand'];x=s['modules'];z=s['direct'];v=s['served']
    used=pair[s['active_arcs']];first=s['first'];last=s['last'];tol=1e-5
    ok=(np.allclose(x,np.rint(x),rtol=0,atol=tol) and x.min()>=-tol and np.all(z.sum(axis=0)+v.sum(axis=0)==1)
        and np.all(~z|(ds<=a['radius'][:,None])) and np.all(z<=x[:,None]+tol) and np.all(v<=x[:,None]+tol)
        and np.all(z@q+v@q<=a['capacity']*x+tol))
    meters=0.;uncovered=~(ds<=a['radius'][:,None]).any(axis=0)
    ok &= bool(first.sum()>=np.ceil(q[uncovered].sum()/d['payload']))
    if len(np.unique(used[:,0]))!=len(used) or len(np.unique(used[:,1]))!=len(used):
        return dict(passed=False,objective=0.)
    successors=dict(used.tolist())
    for i in range(I):
        seen=set();terminals=set()
        for start in np.flatnonzero(first[i]):
            here=int(start);travel=ds[i,start];payload=0.
            while True:
                if here in seen or not v[i,here]:return dict(passed=False,objective=0.)
                seen.add(here);payload+=q[here];nxt=successors.get(i*J+here)
                if nxt is None:break
                travel+=dc[here,nxt%J];here=nxt%J
            terminals.add(here);travel+=ds[i,here];meters+=travel
            ok &= bool(travel<=d['length_limit']+tol and payload<=d['payload']+tol)
        ok &= seen==set(np.flatnonzero(v[i])) and terminals==set(np.flatnonzero(last[i]))
    ok &= len(used)==int(v.sum()-first.sum())
    obj=a['fixed']@x+d['direct_weight']*np.sum(ds*z)+d['route_weight']*meters
    return dict(passed=bool(ok),objective=float(obj),routes=int(first.sum()))
