"""P0164 registered large-instance feasibility checks."""

import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import dijkstra

def verify(d,data,s):
    a=dict(data) if hasattr(data,'files') else data
    n=d['stations']
    x,t,length,cost,p=(s[k] for k in ('open','terminal','distance','paid','links'))
    E=len(a['length'])
    if tuple(map(len,(x,t,length,cost,p)))!=(n,n,n,n,E) or not all(np.isfinite(v).all() for v in (x,t,length,cost,p)):
        return dict(passed=False,objective=0.)
    err=0.

    def le(v):
        nonlocal err
        err=max(err,float(np.max(v,initial=0.)))

    for v in (x,t,p):
        le(-v)
        le(v-1)
        le(abs(v-np.rint(v)))
    le(t-x)
    covered=np.add.reduceat(t[a['cover_site']],a['cover_ptr'][:-1])
    le(1-covered)
    le(abs(np.bincount(a['edge_to'],weights=p,minlength=n)-x))
    sel=np.flatnonzero(p>.5)
    tail=a['edge_from'][sel]
    head=a['edge_to'][sel]
    le(1-np.r_[x,1][tail])
    graph=sparse.csr_matrix((a['length'][sel],(tail,head)),shape=(n+1,n+1))
    paths=dijkstra(graph,directed=True,indices=n)[:n]
    enabled=x>.5
    if not np.isfinite(paths[enabled]).all():
        return dict(passed=False,objective=0.,reason='A selected relay chain does not start at a hub.')
    paths[~enabled]=0
    le(abs(paths-length))
    le(abs(paths*t-cost))
    le(length-d['distance_upper'])
    objective=(1-d['theta'])/d['beta2']*x.sum()+d['theta']/d['beta1']*(paths@t)
    return dict(passed=bool(err<=1e-5),objective=float(objective),max_violation=err)
