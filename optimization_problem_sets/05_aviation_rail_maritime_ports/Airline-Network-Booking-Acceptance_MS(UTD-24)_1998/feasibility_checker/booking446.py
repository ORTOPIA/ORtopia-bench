"""P0446 registered large-instance feasibility checks."""

import numpy as np

def graph(a):
    cap=a['capacity'];use=a['itinerary'];T=len(a['prob'])
    dims=tuple((1+cap).tolist());states=np.array(list(np.ndindex(dims)),dtype='i2')
    stride=np.array([np.prod(dims[i+1:],dtype=int) for i in range(len(dims))])
    valid=(states[:,None,:]>=use[None,:,:]).all(axis=2)
    next_state=np.arange(len(states))[:,None]-use@stride
    full=len(states)-1
    reachable=np.zeros(len(states),bool);reachable[full]=True
    indices=np.full((T,len(states)),-1,dtype='i4')
    node_count=0;parents=[];child=[];product=[];time=[];state=[]
    for t in range(T):
        active=np.flatnonzero(reachable);indices[t,active]=np.arange(node_count,node_count+len(active));node_count+=len(active)
        s,j=np.where(valid & reachable[:,None])
        parents.append(indices[t,s]);child.append(next_state[s,j]);product.append(j);time.append(np.full(len(j),t));state.append(s)
        reachable[next_state[s,j]]=True
    t,j,s,dest,parent=(np.concatenate(v).astype('i4') for v in (time,product,state,child,parents))
    return indices,t,j,s,dest,parent

def verify(d,a,sol):
    a=dict(a)
    idx,t,j,s,child,parent=graph(a);frac=sol['acceptance_fraction'];S=idx.shape[1]
    if frac.shape!=t.shape or not np.all((frac>=0)&(frac<=1)):return dict(passed=False,objective=0.)
    state=np.zeros(S);state[-1]=1.;revenue=0.
    boundaries=np.searchsorted(t,np.arange(len(idx)+1))
    for step in range(len(idx)):
        sl=slice(boundaries[step],boundaries[step+1])
        src=s[sl];dst=child[sl];prod=j[sl];f=frac[sl]
        sales=state[src]*a['prob'][step,prod]*f
        # Integrate the accepted top fraction of the original fare distribution.
        avg=a['hi'][step,prod]-.5*f*(a['hi'][step,prod]-a['lo'][step,prod])
        if 'fare_exponent' in a:
            b=a['fare_exponent'][step,prod]
            lo,hi=a['lo'][step,prod],a['hi'][step,prod]
            gross=lo*f+(hi-lo)*b/(b+1)*(1-(1-f)**(1+1/b))
            revenue+=float((state[src]*a['prob'][step,prod])@gross)
        else:
            revenue+=float(sales@avg)
        state+=np.bincount(dst,weights=sales,minlength=S)-np.bincount(src,weights=sales,minlength=S)
    return dict(passed=bool(np.min(state)>=-1e-9 and abs(state.sum()-1)<1e-8),objective=revenue)
