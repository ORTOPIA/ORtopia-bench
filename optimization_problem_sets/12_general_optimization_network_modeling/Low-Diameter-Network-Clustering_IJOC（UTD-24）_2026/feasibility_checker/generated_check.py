"""Feasibility checks for freshly generated instances."""

import math
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


def verify(d, a, s, instance, scratch):
    from scipy import sparse
    n=d['vertices']
    ptr=s['offset']
    raw=s['members']
    require(ptr.ndim==1 and ptr.dtype.kind in 'iu' and len(ptr)>=2 and ptr[0]==0 and ptr[-1]==n and np.all(ptr[1:]>ptr[:-1]), 'Invalid partition offsets')
    require(raw.shape==(n,) and raw.dtype.kind in 'iu' and np.all((raw>=0)&(raw<n)), 'Invalid member index')
    members=raw.astype(int)
    require((np.bincount(members,minlength=n)==1).all(),'Every vertex must be covered once')
    widths=np.diff(ptr.astype(int))
    group=np.empty(n,int)
    group[members]=np.repeat(np.arange(len(widths)),widths)
    active=members[widths[group[members]]>1]
    if len(active):
        u,v=a['edges'].T
        keep=group[u]==group[v]
        u,v=u[keep],v[keep]
        nodes=np.arange(n)
        graph=sparse.csr_matrix((np.ones(n+2*len(u),bool),(np.r_[nodes,u,v],np.r_[nodes,v,u])),shape=(n,n))
        # Closed neighborhoods ensure that the Boolean matrix power
        # records every path of length at most s within each club.
        for start in range(0,len(active),8192):
            ids=active[start:start+8192]
            reaches=graph[ids]
            for _ in range(1,d['s']):reaches=reaches@graph
            require(np.array_equal(np.diff(reaches.indptr),widths[group[ids]]),'Club diameter exceeds s')
    return result(len(widths))
