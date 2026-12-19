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
    roles=a['role_options']
    active=roles.any(axis=2)
    n,m,p=roles.shape
    choice=s['choice']
    require(choice.shape==(n,m) and choice.dtype.kind in 'iu', 'Use one direct option column per role')
    require(np.all(choice[~active]==-1) and np.all((choice[active]>=0)&(choice[active]<p)), 'Inactive roles use -1')
    i,j=np.nonzero(active)
    col=choice[i,j].astype(int)
    require(roles[i,j,col].all(), 'Ineligible option for role')
    resource=a['options'][i,col]
    require(len(np.unique(i*d['resource_count']+resource))==i.size, 'Each role needs a distinct resource')
    start,duration=(s[key].astype(float) for key in ('start','duration'))
    require(start.shape==duration.shape==(n,) and s['makespan'].size==1, 'Invalid timeline shape')
    cost=finite(s['makespan'].item())
    tol=2e-5
    end=start+duration
    require((start>=-tol).all() and (end<=cost+tol).all(), 'Invalid horizon')
    require((duration[i]>=a['processing'][i,col]-tol).all(), 'Insufficient duration')
    src,dst=a['precedence'].T
    require((end[src]<=start[dst]+tol).all(), 'Precedence violation')
    for v in np.unique(resource):
        ops=i[resource==v]
        order=ops[np.argsort(start[ops])]
        require((end[order[:-1]]<=start[order[1:]]+tol).all(), 'Overlapping resource use')
    return result(cost)
