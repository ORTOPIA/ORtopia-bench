"""P0429 registered large-instance feasibility checks."""

import numpy as np
from scipy import sparse

def incidences(d,a):
    e=a['edges'];k=np.arange(len(e));n=d['nodes']
    incidence=sparse.csr_matrix((np.r_[np.ones(len(e)),-np.ones(len(e))],
                                 (np.r_[e[:,0],e[:,1]],np.tile(k,2))),shape=(n,len(e)))
    return incidence

def crossing(d,a):
    cand=a['edges'][d['base_edges']:]
    incoming=[];other=[];zone=[]
    for z,node in enumerate(a['zones']):
        entered=np.flatnonzero(cand[:,1]==node);incident=np.flatnonzero(np.any(cand==node,axis=1))
        for e in entered:
            # The e==f case follows already from y_e<=x_e and z>=0.
            neighbors=incident[incident!=e]
            incoming.extend([e]*len(neighbors));other.extend(neighbors);zone.extend([z]*len(neighbors))
    return tuple(np.asarray(x,dtype='i4') for x in (incoming,other,zone))

def verify(d,a,s):
    x=s['links'];z=s['intersections'];v=s['value'];f=s['flow'];base=d['base_edges'];tol=2e-5
    entered,other,zone=crossing(d,a)
    residual=incidences(d,a)@f.T
    idx=np.arange(len(v));residual[a['od'][:,0],idx]-=1;residual[a['od'][:,1],idx]+=1
    travel=f@a['time'];b1,b2=d['beta']
    ok=(all(np.allclose(w,np.rint(w),atol=1e-6,rtol=0) and w.min()>=-tol and w.max()<=1+tol for w in (x,z))
        and a['edge_cost']@x<=d['edge_budget']+tol and a['node_cost']@z<=d['node_budget']+tol
        and f.min()>=-tol and f.max()<=1+tol and np.max(np.abs(residual))<=tol and np.all(f[:,base:]<=x+tol)
        and v.min()>=-tol and np.all(v<=1-b1*travel+tol) and np.all(v<=1+(b2-b1)*d['breakpoint']-b2*travel+tol))
    for k in range(0,len(entered),200):
        sel=slice(k,k+200)
        ok &= bool(np.all(f[:,base+entered[sel]]<=x[other[sel]]+z[zone[sel]]+tol))
    return dict(passed=bool(ok),objective=float(a['weight']@v))
