"""P0161 registered large-instance feasibility checks."""

import numpy as np
from scipy.sparse.csgraph import shortest_path

def catalog(d,a):
    N,V,H,T=d['aircraft'],d['stations'],d['horizon'],d['turn']
    travel=a['travel'];z=travel.copy()+T;np.fill_diagonal(z,0)
    fastest=shortest_path(z,directed=True);ii,jj=np.where(travel>0)
    nlist=[];ilist=[];jlist=[];tlist=[]
    n,t=np.indices((N,H));b=a['base'][:,None]
    for i,j in zip(ii,jj):
        # Earliest departure from i, then latest arrival permitting return to base.
        low=T+fastest[b,i];after=np.where(j==b,0,fastest[j,b])
        allowed=(t>=low)&(t+travel[i,j]+after<=H)&(a['energy'][:,i,j,None]<=a['battery'][:,None]-d['minimum_soc'])
        nn,tt=np.nonzero(allowed);nlist.append(nn);tlist.append(tt)
        ilist.append(np.full(len(nn),i));jlist.append(np.full(len(nn),j))
    n,i,j,t=[np.concatenate(v).astype('int32') for v in (nlist,ilist,jlist,tlist)]
    flight=np.arange(len(n),dtype='int32');ids=np.full((N,V,V,H),-1,dtype='int32');ids[n,i,j,t]=flight
    gset=[];fset=[];hset=[]
    for g,(o,end,q,last,allow) in enumerate(zip(a['origin'],a['destination'],a['request'],a['latest'],a['transfer_allowed'])):
        tt=np.arange(q,min(last,H-1)+1);fits=a['seats']>=a['people'][g]
        for mid in range(V):
            if mid==o or (mid!=end and not allow):continue
            f=ids[:,o,mid,tt]
            if mid==end:
                h=np.full_like(f,-1);valid=(f>=0)&fits[:,None]
            else:
                tt2=tt+travel[o,mid]+T
                h=ids[:,mid,end,np.minimum(tt2,H-1)]
                valid=(f>=0)&(h>=0)&(tt2[None,:]<H)&fits[:,None]
                # Minimum departure-to-final energy with maximum possible transfer charging.
                e1=a['energy'][:,o,mid];e2=a['energy'][:,mid,end];recharge=a['charge_rate']*T*a['primary'][mid]
                valid&=(e1+e2<=a['battery']-d['minimum_soc']+recharge)[:,None]
            if valid.any():
                first=f[valid];second=h[valid];gset.append(np.full(len(first),g,dtype='int32'));fset.append(first);hset.append(second)
    g,f,h=map(np.concatenate,(gset,fset,hset))
    return n,i,j,t,g,f,h

def verify(d,a,sol):
    bad=dict(passed=False);C=catalog(d,a);n,i,j,t,g,f,h=C;N,V,H,T=d['aircraft'],d['stations'],d['horizon'],d['turn']
    def valid(k,size):
        v=np.asarray(sol[k])
        return v.ndim==1 and v.dtype.kind in 'iu' and np.all((v>=0)&(v<size)) and len(v)==len(np.unique(v))
    if not valid('flights',len(n)) or not valid('tickets',len(g)):return bad
    flights=sol['flights'];tickets=sol['tickets'];members=set(map(int,flights));pad=np.zeros((V,H),int);corr=np.zeros((V,V,H),int)
    prev={};nextflight={};use=np.zeros(len(n),int);people=np.zeros(len(n),int)
    for ac in range(N):
        selected=flights[n[flights]==ac];seq=selected[np.argsort(t[selected])]
        if not 2<=len(seq)<=d['route_slots']:return bad
        loc=a['base'][ac];last=0;battery=a['battery'][ac]
        for k,edge in enumerate(seq):
            depart=t[edge]
            if i[edge]!=loc or depart<last+T:return bad
            prev[edge]=last
            if k:nextflight[seq[k-1]]=edge
            pad[loc,last:depart]+=1
            if a['primary'][loc]:battery=min(a['battery'][ac],battery+(depart-last)*a['charge_rate'][ac])
            battery-=a['energy'][ac,loc,j[edge]]
            if battery<d['minimum_soc']:return bad
            last=depart+a['travel'][loc,j[edge]];corr[loc,j[edge],depart:last]+=1;loc=j[edge]
        if loc!=a['base'][ac] or last>H:return bad
        pad[loc,last:H]+=1
    if np.any(pad>a['pads'][:,None]) or np.any(corr>a['corridor'][:,:,None]):return bad
    if len(np.unique(g[tickets]))!=len(tickets):return bad
    for k in tickets:
        p=g[k];one=f[k];two=h[k]
        if one not in members or i[one]!=a['origin'][p] or prev[one]>a['request'][p] or not a['request'][p]<=t[one]<=a['latest'][p]:return bad
        edges=[one]
        if two>=0:
            if nextflight.get(one)!=two or not a['transfer_allowed'][p] or j[one]!=i[two] or n[one]!=n[two] or t[two]!=t[one]+a['travel'][i[one],j[one]]+T:return bad
            edges.append(two)
        if j[edges[-1]]!=a['destination'][p]:return bad
        for edge in edges:use[edge]+=1;people[edge]+=a['people'][p]
    if np.any(use>2) or np.any(people>a['seats'][n]):return bad
    value=(a['fare']+a['penalty'])[g[tickets]].sum()-a['penalty'].sum()-a['cost'][n[flights],i[flights],j[flights]].sum()
    return dict(passed=True,objective=float(value),flights=len(flights),served_groups=len(tickets),transferred_groups=int(np.count_nonzero(h[tickets]>=0)))
