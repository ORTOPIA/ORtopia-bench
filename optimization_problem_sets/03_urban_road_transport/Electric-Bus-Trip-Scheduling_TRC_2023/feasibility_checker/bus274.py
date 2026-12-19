"""P0274 registered large-instance feasibility checks."""

import numpy as np

def network(d,a):
    n,T=d['stops'],d['horizon'];G=len(a['origin']);D=len(a['approach'])
    nodes=n*(T+1);source=nodes;sink=source+1
    # Columns carry physical operation, line/depot reference and departure tick.
    records=[]
    def add(u,v,kind,ref,t,drive,profit):
        records.append((u,v,kind,ref,t,drive,profit))
    add(source,sink,0,0,0,0,0)
    for depot in range(D):
        for stop in range(n):
            drive=int(a['approach'][depot,stop])
            add(source,stop,1,depot,0,drive,-d['deadhead_cost']*drive)
            add(T*n+stop,sink,2,depot,T,drive,-d['deadhead_cost']*drive)
    for t in range(T):
        for s in range(n):add(t*n+s,(t+1)*n+s,3,s,t,0,0)
        for l in range(G):
            u=int(a['origin'][l]);v=int(a['destination'][l])
            travel=int(a['trip'][l]);arrive=t+travel+d['dwell_ticks']
            if arrive<=T:add(t*n+u,arrive*n+v,4,l,t,travel,int(a['revenue'][l]))
            travel=int(a['empty'][l]);arrive=t+travel
            if arrive<=T:add(t*n+u,arrive*n+v,5,l,t,travel,-d['deadhead_cost']*travel)
    return np.array(records,dtype='i4').T.copy()

def verify(d,a,s):
    K,n,T=d['buses'],d['stops'],d['horizon'];bus=s['bus'];edge=s['arc']
    u,v,kind,ref,t,drive,pay=network(d,a);dep=np.zeros((len(a['origin']),T),int)
    if (bus.ndim!=1 or edge.shape!=bus.shape or not np.issubdtype(bus.dtype,np.integer)
        or not np.issubdtype(edge.dtype,np.integer) or np.any((bus<0)|(bus>=K)) or np.any((edge<0)|(edge>=len(u)))):return dict(passed=False,objective=0.)
    value=0;longest=0
    for k in range(K):
        ix=edge[bus==k];position=n*(T+1)
        if not len(ix) or len(set(ix))!=len(ix):return dict(passed=False,objective=0.)
        successor=dict(zip(u[ix],ix))
        if len(successor)!=len(ix):return dict(passed=False,objective=0.)
        count=energy=trips=0;garage=None
        while position in successor:
            j=successor[position];op=kind[j];label=ref[j]
            if op==1:garage=label;value-=int(a['activation'][k])
            if op==2 and garage!=label:return dict(passed=False,objective=0.)
            if op==4:dep[label,t[j]]+=1;trips+=1
            energy+=int(drive[j])*int(a['service_rate' if op==4 else 'empty_rate'][k])
            value+=int(pay[j]);position=v[j];count+=1
        if position!=n*(T+1)+1 or count!=len(ix) or energy>a['battery'][k]:return dict(passed=False,objective=0.)
        longest=max(trips,longest)
    for l,row in enumerate(dep):
        length=T-int(a['trip'][l])-d['dwell_ticks']+1;times=np.flatnonzero(row[:length])
        if np.any(row>1) or (len(times)>1 and np.diff(times).min()<a['min_gap'][l]):return dict(passed=False,objective=0.)
        # Include the prefix and suffix with no service.
        gaps=np.diff(np.r_[-1,times,length])-1
        if gaps.max()>=a['max_gap'][l]:return dict(passed=False,objective=0.)
    return dict(passed=True,objective=float(value),services=int(dep.sum()),most_services_on_one_bus=longest)
