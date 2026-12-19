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
    from accept459 import layers
    from itertools import permutations
    from functools import lru_cache
    a=dict(a)
    r,m,h,y=(s[key].astype(float) for key in ('root','middle','post','late'))
    require(set(s)<={'root','middle','post','late','additional_accept'}, 'Unknown policy component')
    require(r.shape==(2,) and abs(r.sum()-1)<1.e-8 and all(v.ndim==1 and np.all((v>=0)&(v<=1+1.e-8)) for v in (r,m,h,y)),'Invalid policy probabilities')
    parent,target,gain,prefix,mask=layers(d,a)
    J,K=d['first'],d['second']
    H=len(prefix)
    leaf,action=np.nonzero(mask.reshape(-1,4))
    require(m.shape==parent.shape and h.shape==(H,) and y.shape==leaf.shape, 'Invalid occupation dimensions')
    fp=a['first_weight']/a['first_weight'].sum()
    sp=a['second_weight']/a['second_weight'].sum()
    def check(x,z):
        require(np.allclose(x,z,atol=1.e-9,rtol=1.e-8) and np.all((x==0)==(z==0)), 'Occupation flow mismatch')
    check(np.bincount(parent,weights=m,minlength=2*J),np.repeat(r,J))
    check(h,np.bincount(target,weights=m*fp[parent%J],minlength=H))
    check(np.bincount(leaf,weights=y,minlength=H*K),np.repeat(h,K))
    value=m@(gain*fp[parent%J])+y@(np.array([0,1,1,2])[action]*sp[leaf%K])
    # An omitted continuation declines every later request. A supplied
    # table specifies admission by release epoch and observed address.
    # This policy waits for the final relevant release, traverses the
    # existing tour and serves new admissions in release order.
    coords=a['additional_xy']
    weights=a['additional_weight']
    choice=s.get('additional_accept',np.zeros_like(weights))
    require(choice.shape==weights.shape and np.all((choice==0)|(choice==1)),'Invalid continuation policy')
    if not choice.any():return result(value,'policy_value')
    active=np.flatnonzero(choice.any(axis=1))
    last=int(a['additional_release'][active[-1]])
    value+=np.sum((choice*weights).sum(axis=1)/weights.sum(axis=1))
    # Dynamic programming gives the longest continuation among every
    # positive-probability combination, retaining a rejected branch.
    def distance(u,v):
        return abs(int(u[0])-int(v[0]))+abs(int(u[1])-int(v[1]))
    @lru_cache(None)
    def worst(u,stage):
        if stage==len(active):return distance(u,(0,0))
        i=active[stage]
        terms=[distance(u,p)+worst(tuple(p),stage+1) for p in coords[i,choice[i]==1]]
        if not choice[i].all():terms.append(worst(u,stage+1))
        return max(terms)
    xy=a['xy']
    @lru_cache(None)
    def finish(u):return worst(tuple(xy[u]),0)
    @lru_cache(None)
    def route(start,visits):
        best=math.inf
        for order in permutations(visits):
            seq=(start,)+order
            score=finish(seq[-1])+sum(distance(xy[i],xy[j]) for i,j in zip(seq,seq[1:]))
            best=min(best,score)
        return best
    for j in np.flatnonzero(y>0):
        i,outcome=divmod(int(leaf[j]),K)
        start,when,due=prefix[i]
        visits=tuple(v for v in due if v!=start)
        visits+=tuple(3+J+2*outcome+i for i in range(2) if action[j]&(1<<i))
        require(max(last,when)+route(start,visits)<=d['horizon'],'Insufficient time to complete all possible admissions')
    return result(value,'policy_value')
