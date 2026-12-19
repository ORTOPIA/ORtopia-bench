"""P0010 registered large-instance feasibility checks."""

import numpy as np

def network(d,a):
    o = d['orders']
    p = 2*o
    t = 2*p
    owner = np.tile(np.repeat(np.arange(o),2),2)
    task = np.arange(t)
    # Two alternatives of the same type cannot both be chosen; within the
    # same order the only permitted chronological dependency is pickup then delivery.
    possible = (owner[:,None]!=owner[None,:]) | ((task[:,None]<p)&(task[None,:]>=p))
    # Earliest direct arrival in a metric is a valid lower bound for any route prefix.
    earliest = np.min(a['courier_release'][:,None]+a['first'],axis=0)
    possible &= earliest[:,None]+a['service'][:,None]+a['empty'] <= a['latest'][None,:]+1e-9
    u,v = (x.astype('int32') for x in np.nonzero(possible))
    pair_p = np.repeat(np.arange(p,dtype='int32'),2)
    pair_l = p+np.repeat(np.arange(o,dtype='int32')*2,4)+np.tile([0,1],2*o)
    return u,v,pair_p,pair_l

def verify(d,data,sol):
    a=dict(data) if hasattr(data,'files') else data
    x=np.asarray(sol['v'])
    o,r,h=d['orders'],d['riders'],d['drones']
    t=4*o
    p=2*o
    u,v,fp,fl=network(d,a)
    k=len(u)
    widths=(t,t,t,h*t,r*t,r*t,r,r*k)
    if x.shape!=(sum(widths),) or not np.isfinite(x).all():
        return dict(passed=False,objective=0.)
    beta,tc,td,dr,first,last,idle,links=np.split(x,np.cumsum(widths)[:-1])
    dr,first,last,links=(dr.reshape(h,t),first.reshape(r,t),last.reshape(r,t),links.reshape(r,k))
    violation=0.

    def le(z):
        nonlocal violation
        violation=max(violation,float(np.max(z,initial=0.)))

    le(-x)
    H=a['latest'].max()
    for z in (beta,dr,first,last,idle,links):
        le(z-1)
        le(abs(z-np.round(z)))
    served=beta[:p].reshape(o,2).sum(axis=1)
    le(served-1)
    le(abs(served-beta[p:].reshape(o,2).sum(axis=1)))
    le(tc-a['latest']*beta)
    le(td-H)
    le(tc[:p]+a['service'][:p]*beta[:p]-td[:p])
    le(td[p:]-tc[p:])
    le(dr.sum(axis=1)-1)
    flown=np.sum(dr*(a['reposition'][:,fp]+a['flight']),axis=1)
    le(flown-a['drone_limit'])
    used=dr.sum(axis=0)
    le(beta[fp]+beta[fl]-1-used)
    le(td[fp]+a['flight']-(H+a['flight'])*(1-used)-td[fl])
    le((a['drone_release'][:,None]+a['reposition'])*dr.reshape(h,p,2).sum(axis=2)-td[:p])
    objective=a['order_value']@served-a['drone_cost']@flown
    total=np.zeros(t)
    for j in range(r):
        trip=links[j]
        out=np.bincount(u,weights=trip,minlength=t)+last[j]
        inc=np.bincount(v,weights=trip,minlength=t)+first[j]
        total+=out
        le(abs(inc-out))
        le(out-1)
        le(abs(first[j].sum()+idle[j]-1))
        le(abs(last[j].sum()+idle[j]-1))
        le((a['first'][j]+a['courier_release'][j])*first[j]-tc)
        step=a['service'][u]+a['empty'][u,v]
        le(tc[u]+step-(a['latest'][u]+step)*(1-trip)-tc[v])
        travel=(a['first'][j]@first[j]+(a['service']+a['last'][j])@last[j]+step@trip)
        le(travel-a['courier_limit'][j])
        objective-=a['courier_cost'][j]*travel
    le(abs(total-beta))
    return dict(passed=bool(violation<=1e-5),objective=float(objective),max_violation=violation)
