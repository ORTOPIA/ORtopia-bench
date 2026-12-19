"""P0348 registered large-instance feasibility checks."""

import numpy as np

def trip_data(d,a):
    origin,end=a['origin'],a['destination'];D,R=d['depot'],d['station']
    return (a['energy'][D,origin],a['energy'][end,D],a['energy'][end,R],a['energy'][R,origin],
            a['finish']+a['travel'][end,R],a['start']-a['travel'][R,origin])

def tariff(a,beg,end):
    edges=a['breaks']
    lengths=np.maximum(0,np.minimum(edges[1:],end)-np.maximum(edges[:-1],beg))
    return float(lengths@a['price'])

def verify(d,a,s):
    n=len(a['start']);Q=d['capacity'];g=d['charge_rate'];f,b,tr,fr,at,leave=trip_data(d,a)
    first,last,i,j,flag=(s[k] for k in ('first','last','before','after','recharge'))
    bad=dict(passed=False,objective=0.)
    if (any(np.asarray(arr).ndim!=1 or not np.issubdtype(arr.dtype,np.integer) for arr in (first,last,i,j,flag))
        or any(np.any((arr<0)|(arr>=n)) for arr in (first,last,i,j))
        or len(first)!=len(last) or len(first)>d['max_buses'] or not len(first) or len(i)!=len(j) or len(i)!=len(flag)
        or np.any((flag!=0)&(flag!=1)) or not np.array_equal(np.sort(np.r_[first,j]),np.arange(n))
        or not np.array_equal(np.sort(np.r_[last,i]),np.arange(n))):return bad
    nxt={int(u):(int(v),int(c)) for u,v,c in zip(i,j,flag)};seen=set()
    money=float(d['fixed_cost']*len(first));longest=0;fills=0
    for u in first:
        battery=Q-f[u];count=0
        while True:
            if u in seen:return bad
            seen.add(u);count+=1;battery-=a['use'][u]
            if battery<min(b[u],tr[u]):return bad
            if u not in nxt:
                if battery<b[u]:return bad
                break
            v,charge=nxt[u];site=a['destination'][u];target=a['origin'][v]
            if charge:
                battery-=tr[u];end=at[u]+(Q-battery)/g
                if battery<0 or end>leave[v]+1e-8:return bad
                money+=g*tariff(a,at[u],end);battery=Q-fr[v];fills+=1
            else:
                if a['finish'][u]+a['travel'][site,target]>a['start'][v]:return bad
                battery-=a['energy'][site,target]
            u=v
        longest=max(longest,count)
    return dict(passed=len(seen)==n,objective=money,buses=len(first),max_trips_on_bus=longest,full_recharges=fills)
