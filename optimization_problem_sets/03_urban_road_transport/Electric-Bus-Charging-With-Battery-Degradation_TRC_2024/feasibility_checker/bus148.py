"""P0148 registered large-instance feasibility checks."""

import numpy as np

def connections(d,a):
    n=d['trips'];G=d['types']*d['depots']
    gap=a['start'][None,:]-a['finish'][:,None]-d['minimum_turn']-a['dead_minutes']
    admissible=np.broadcast_to((gap>=0)[None,:,:],(G,n,n)).copy()
    restricted=(~a['peak'][:,None])&a['peak'][None,:]
    for g in range(0,G,2):admissible[g]&=~restricted
    g,i,j=np.nonzero(admissible)
    return g,i,j,gap[i,j]

def wear(a,k,lo,hi):
    bands=a['band']
    intersection=np.maximum(0.,np.minimum(hi[...,None],bands[1:])-np.maximum(lo[...,None],bands[:-1]))
    return (intersection*a['wear'][k]).sum(axis=-1)*a['battery'][k]

def verify(d,a,s):
    g,i,j,minutes=connections(d,a);kt=g%2;n=d['trips'];G=4;tol=2.e-5
    q=s['charge'];x=s['route'];src=s['start'];end=s['finish'];pre=s['pre'];post=s['post']
    if any(not np.isfinite(u).all() for u in (q,x,src,end,pre,post)):return dict(passed=False,objective=0.)
    if any(np.abs(u-np.rint(u)).max()>tol or u.min()< -tol or u.max()>1+tol for u in (x,src,end)):
        return dict(passed=False,objective=0.)
    x=np.rint(x).astype(bool);src=np.rint(src).astype(int);end=np.rint(end).astype(int)
    first=src.copy();last=end.copy()
    np.add.at(first,(g[x],j[x]),1);np.add.at(last,(g[x],i[x]),1)
    valid=(np.array_equal(first,last) and np.all(first.sum(axis=0)==1) and np.all(src.sum(axis=1)<=a['fleet'].ravel())
           and pre.min()>=d['low']-tol and post.min()>=d['low']-tol and pre.max()<=d['high']+tol and post.max()<=d['high']+tol)
    steps=np.zeros((G,n),dtype='i4')
    steps[src==1]=1
    for b,c,e in zip(g[x],i[x],j[x]):steps[b,e]=steps[b,c]+1
    cost=0.
    for b in range(G):
        k=b%2;E=a['battery'][k];u=first[b].astype(bool);active=src[b].astype(bool)
        valid &= np.all(np.abs(pre[b]-post[b]-u*a['trip_kwh'][k]/E)<=tol)
        valid &= np.all(np.abs(pre[b,active]-d['high']+a['initial_kwh'][b//2,k,active]/E)<=tol)
        cost+=a['fixed'][k]*src[b].sum()+wear(a,k,post[b,u],pre[b,u]).sum()
    E=a['battery'][kt];dead=a['dead_kwh'][kt,i,j]/E
    valid &= np.all(q>=-tol) and np.all(q<=x*np.minimum(1.,minutes*d['charging_rate']/E)+tol)
    top=pre[g,j]+dead
    valid &= np.all(np.abs(top[x]-post[g[x],i[x]]-q[x])<=tol) and np.all(top[x]<=1+tol)
    cost+=(q*E).sum()*d['electricity']
    for k in range(2):
        active=x&(kt==k)
        cost+=wear(a,k,post[g[active],i[active]],top[active]).sum()
        cost+=wear(a,k,pre[g[active],j[active]],top[active]).sum()
    return dict(passed=bool(valid),objective=float(cost),maximum_duty_length=int(steps.max()),active_connections=int(x.sum()))
