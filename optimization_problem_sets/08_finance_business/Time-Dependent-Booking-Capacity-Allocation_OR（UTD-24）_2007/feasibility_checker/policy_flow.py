"""P0448 registered large-instance feasibility checks."""

from itertools import product
import numpy as np

def graph(a):
    c=a['capacity'];A=a['incidence']
    states=np.array(list(product(*(range(i+1) for i in c))),dtype='i4')
    owner,ticket=np.nonzero(np.all(states[:,None,:]>=A[None,:,:],axis=2))
    child=np.ravel_multi_index((states[owner]-A[ticket]).T,c+1)
    first=np.searchsorted(owner,np.arange(len(states)+1))
    depth=np.full(len(states),np.iinfo('i4').max,dtype='i4');depth[-1]=0
    # A purchased ticket strictly reduces the mixed-radix inventory index.
    for s in range(len(states)-1,-1,-1):
        if depth[s]<len(states):
            np.minimum.at(depth,child[first[s]:first[s+1]],depth[s]+1)
    return states,owner,ticket,child,depth

def stages(d,a):
    states,owner,ticket,child,depth=graph(a)
    T=d['periods']
    levels=[]
    # Once all physically reachable states can occur the stage map stabilizes.
    for t in range(min(T,int(depth.max())+1)):
        here=np.flatnonzero(depth<=t)
        local=np.full(len(states),-1,dtype='i4');local[here]=np.arange(len(here))
        opening=depth[owner]<=t
        levels.append((here,local,local[owner[opening]],ticket[opening],child[opening]))
    return levels+[levels[-1]]*(T-len(levels))

def verify(d,a,s):
    levels=stages(d,a);choice=d['arrival_model']=='choice'
    raw=s['occupancy'];offset=0;physical=np.ones(1);reward=0.;maxerr=0.
    for t,(r,_,owner,item,child) in enumerate(levels):
        mass=raw[offset:offset+len(r)];offset+=len(r)
        action=raw[offset:offset+len(item)];offset+=len(item)
        if len(action)!=len(item) or not np.isfinite(mass).all() or not np.isfinite(action).all():
            return dict(passed=False,objective=0.)
        if choice:
            full=mass+np.bincount(owner,weights=action,minlength=len(r))
            limit=mass[owner]*a['attraction'][item]/d['outside']
            sold=d['arrival']*action
        else:
            full=mass;limit=mass[owner];sold=a['arrival'][t,item]*action
        maxerr=max(maxerr,-mass.min(),-action.min(),(action-limit).max(),
                   abs(full.sum()-1),np.abs(full-physical).max())
        reward+=sold@a['fare'][item]
        if t+1<len(levels):
            following,local,*_=levels[t+1]
            physical=np.bincount(local[child],weights=sold,minlength=len(following))
            physical[local[r]]+=full-np.bincount(owner,weights=sold,minlength=len(r))
    return dict(passed=bool(offset==len(raw) and maxerr<=2.e-5),objective=float(reward),maximum_residual=float(maxerr))
