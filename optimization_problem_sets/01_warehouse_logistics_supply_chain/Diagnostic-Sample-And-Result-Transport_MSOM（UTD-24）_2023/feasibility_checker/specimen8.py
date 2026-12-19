"""P0008 registered large-instance feasibility checks."""

import numpy as np

def inventory(d,a,visit):
    n,T=d['locations'],d['days'];s=n-1;flow=np.zeros((T,s,8));stock=np.zeros((T,s,7));previous=a['initial'].copy()
    for t in range(T):
        flow[t,:,0]=a['arrivals'][t]
        for k in (1,3,5,7):
            keep=visit[t,:s] if k in (1,7) else visit[t,-1]
            flow[t,:,k]=previous[:,k-1]*keep
        for b,k in enumerate((2,4,6)):
            flow[t,:,k]=a['history'][t,:,b]+a['completion'][b,:t+1,t]@flow[:t+1,:,k-1]
        previous=previous+flow[t,:,:7]-flow[t,:,1:];stock[t]=previous
    return flow,stock

def verify(d,a,s):
    n,T=d['locations'],d['days'];dist=a['distance'];days=np.zeros(T);vis=np.zeros((T,n),dtype=bool);counts=[]
    all_edges=[tuple(map(int,v)) for v in s['arcs'].T];good=len(set(all_edges))==len(all_edges) and all(0<=t<T and 0<=i<n and 0<=j<n and i!=j for t,i,j in all_edges)
    if not good:return dict(passed=False,objective=0.)
    for t in range(T):
        edges={(i,j) for h,i,j in all_edges if h==t};starts=[j for i,j in edges if i==0];nextnode={i:j for i,j in edges if i!=0}
        if len(starts)>a['couriers'][t]:return dict(passed=False,objective=0.)
        processed=set();seen=set();vis[t,0]=bool(starts)
        for first in starts:
            i=0;j=first;length=0;stops=0
            while (i,j) in edges and (i,j) not in processed:
                processed.add((i,j));length+=int(dist[i,j]);i=j
                if not i:break
                if i in seen or 2*dist[0,i]>a['radius'][t]:return dict(passed=False,objective=0.)
                vis[t,i]=True;seen.add(i);stops+=1;j=nextnode.get(i,-1)
                if i==n-1 and (stops!=1 or j!=0):return dict(passed=False,objective=0.)
            if i!=0 or length>a['radius'][t] or stops>a['max_stops'][t]:return dict(passed=False,objective=0.)
            days[t]+=length
        if processed!=edges:return dict(passed=False,objective=0.)
        counts.append(len(seen))
    f,z=inventory(d,a,vis)
    violation=max(float(np.max(np.abs(s['flow']-f))),float(np.max(np.abs(s['stock']-z))),float(s['integer_error'][0]),-float(z.min()))
    obj=float(z.sum()/T+np.sum(z[-1]*a['penalty']))
    return dict(passed=bool(violation<1e-5 and days.sum()<=d['budget'] and days[:7].sum()<=d['week_budget']),objective=obj,
                max_violation=violation,total_distance=float(days.sum()),week_distance=float(days[:7].sum()),max_nonhub_visits=max(counts),final_delivered_results=float(f[:,:,-1].sum()))
