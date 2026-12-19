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
    x,z,w=(s[key].astype(float) for key in ('x','partition','pair_moment'))
    P=a['partition_points']
    n,columns=P.shape
    i,j=a['edges'].T
    require(x.shape==(n,) and w.shape==i.shape, 'Expected one moment per interacting pair')
    if z.shape==(n,columns-1):
        require(np.all((z==0)|(z==1)) and np.all(z.sum(axis=1)==1), 'Invalid partition indicators')
        z=z.argmax(axis=1)
    require(z.shape==(n,) and (z==np.rint(z)).all() and np.all((z>=0)&(z<columns-1)), 'Use zero-based interval indices')
    ix=np.arange(n)
    code=z.astype(int)
    lo=P[ix,code]
    hi=P[ix,code+1]
    tol=2e-5
    require(np.all((lo-tol<=x)&(x<=hi+tol)), 'Decision outside chosen interval')
    diag=s.get('diag_moment',x*x).astype(float)
    require(diag.shape==(n,) and np.all((x*x<=diag+tol)&(diag<=(lo+hi)*x-lo*hi+tol)), 'Invalid diagonal moment')
    for u,v,lower in ((lo[i],lo[j],True),(hi[i],hi[j],True),(lo[i],hi[j],False),(hi[i],lo[j],False)):
        plane=u*x[j]+v*x[i]-u*v
        require(np.all(w+tol>=plane) if lower else np.all(w<=plane+tol), 'McCormick envelope')
    count=len(a['low'])
    used=np.bincount(a['pool'],weights=a['resource']*x+a['diag_resource']*diag,minlength=count)
    used+=np.bincount(a['edge_pool'],weights=a['pair_resource']*w,minlength=count)
    require(((a['low']-tol<=used)&(used<=a['high']+tol)).all(), 'Resource bound')
    return result(a['linear']@x+a['edge_cost']@w+a['curvature']@diag)
