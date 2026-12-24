import math
import numpy as np

def pack_rail(plan):
    import base64,zlib,json
    return base64.b64encode(zlib.compress(json.dumps(plan,separators=(',',':'),allow_nan=False).encode())).decode('ascii')


def rail_batch(d,starts,patterns,rule,explicit=(),trace=False,population=None):
    import numpy as np
    # Every array has a separate leading coordinate for the realized demand day.
    P=len(d['scenarios']);n=d['n'];cap=d['capacity'];weights=np.asarray(d['weights']);edges=np.asarray(d['slot_edges'])
    arr=np.asarray([s['od_by_slot'] for s in d['scenarios']]) if population is None else population
    if rule not in ('proportional','nearer_destination_first'):raise ValueError('Unknown boarding allocation rule')
    overrides={};events=[[[],[]] for s in range(P)] if trace else None
    for e in explicit:
        s,x,i,j=(e[k] for k in ('scenario','direction','station','train'));key=x,i,j
        if any(type(z) is not int for z in (s,x,i,j)) or not (0<=s<P and 0<=x<2 and 0<=i<n and 0<=j<len(starts[x])):raise ValueError('Unknown boarding event')
        group=overrides.setdefault(key,{})
        if s in group:raise ValueError('Duplicate boarding override')
        B=np.asarray(e['by_class'])
        if B.shape!=(3,n) or B.dtype.kind not in 'iuf' or not np.isfinite(B).all():raise ValueError('Expected finite three-class OD allocations')
        group[s]=B
    components=np.zeros((P,2));exposed=0;rawcoordinates=0;eligible_events=0;examples=[];directions=[]
    for x in range(2):
        k=len(starts[x]);pattern=np.asarray(patterns[x],bool);a,b=d['short_sections'][x];departure=np.asarray(starts[x])[:,None]+np.asarray(d['offsets'][x])
        arrival=arr[:,x];onboard=np.zeros((P,k,n));delivered=np.zeros(P);final=np.zeros(P);transfer_total=np.zeros(P);z1=np.zeros(P);z2=np.zeros(P);maxload=np.zeros(P)
        fractions=np.clip((departure[:,:,None]-edges[:-1])/(edges[1:]-edges[:-1]),0,1);nxt=-1;next_full=[]
        for j in range(k-1,-1,-1):
            next_full.append(nxt)
            if not pattern[j]:nxt=j
        next_full=next_full[::-1]
        for i in range(n):
            alight=onboard[:,:,i].copy();onboard[:,:,i]=0.;delivered+=alight.sum(1);transfer=np.zeros_like(onboard)
            if i==b:
                transfer[:,pattern,:]=onboard[:,pattern,:];onboard[:,pattern,:]=0.;transfer_total+=transfer.sum(axis=(1,2))
            before=onboard.sum(2);Q=np.zeros((P,3,n));delta=np.diff(fractions[:,i,:],axis=0,prepend=np.zeros((1,len(edges)-1)))
            gtrain=np.einsum('ptz,jt->pjz',arrival[:,:,i,:],delta,optimize=False)
            for j in range(k):
                g=gtrain[:,j,:];short=pattern[j];direct=np.zeros_like(g);xi=np.zeros(P)
                if a<=i<b:
                    direct[:,i+1:b+1]=g[:,i+1:b+1]
                    if short and next_full[j]>=0:
                        arg=d['choice_k1']*(before[:,j]-before[:,next_full[j]])/cap
                        xi=d['choice_k2']/(1+np.exp(np.clip(arg,-700,700)))
                other=g-direct;Q[:,0]+=direct;Q[:,1]+=(1-xi[:,None])*other+transfer[:,j];Q[:,2]+=xi[:,None]*other
                available=Q.copy();served=(not short or a<=i<b) and i<n-1
                if not served:available.fill(0)
                elif short:available[:,1]=0
                eligible=available.sum(axis=(1,2));required=np.minimum(eligible,np.maximum(0,cap-before[:,j]))
                fraction=np.divide(required,eligible,out=np.zeros(P),where=eligible>0)
                B=available*fraction[:,None,None]
                if rule=='nearer_destination_first':
                    # Move mass between two eligible destinations of the same
                    # class without exceeding either positive queue coordinate.
                    for c in range(3):
                        if i+2<n:
                            change=.25*np.minimum(available[:,c,i+1]-B[:,c,i+1],B[:,c,i+2])
                            B[:,c,i+1]+=change;B[:,c,i+2]-=change
                for s,values in overrides.get((x,i,j),{}).items():B[s]=values
                if B.min()<-1e-7 or np.max(B-available)>1e-7 or np.max(abs(B.sum(axis=(1,2))-required))>1e-7:raise ValueError('Boarding exceeds eligibility/queue, vehicle capacity, or fails compulsory saturated loading')
                # Two strictly interior OD coordinates can exchange passengers
                # while holding the event's compulsory total fixed. Downstream
                # states follow by the same saturating feasible recurrence.
                if rule=='proportional':
                    interior=(B>1e-6)&(available-B>1e-6);cnt=interior.sum((1,2));exposed+=int(cnt[cnt>=2].sum());eligible_events+=int((cnt>=2).sum())
                    if len(examples)<3 and (cnt>=2).any():
                        s=int(np.flatnonzero(cnt>=2)[0]);ij=np.argwhere(interior[s])[:2]
                        first=(s,int(ij[0,0]),int(ij[0,1]));second=(s,int(ij[1,0]),int(ij[1,1]))
                        margin=min(B[first],B[second],available[first]-B[first],available[second]-B[second])
                        examples.append(dict(scenario=s,direction=x,train=j,station=i,by_class=B[s].tolist(),two_coords=ij.tolist(),exchange=float(margin/3)))
                Q-=B;onboard[:,j,:]+=B.sum(1);load=onboard[:,j,:].sum(1);maxload=np.maximum(maxload,load);stranded=eligible-required;z2+=stranded
                if i<n-1:z1+=np.maximum(0,load/cap-d['load_ub'])+d['underload_weight']*np.maximum(0,d['load_lb']-load/cap)
                if trace:
                    for s in range(P):
                        events[s][x].append(dict(direction=x,train=j,station=i,departure=float(departure[j,i]),new_arrivals=float(g[s].sum()),destination_alighting=float(alight[s,j]),transfer_alighting=float(transfer[s,j].sum()),load_before=float(before[s,j]),xi=float(xi[s]),next_full=next_full[j],eligible_waiting=float(eligible[s]),boarded=float(required[s]),load_after=float(load[s]),stranded_eligible=float(stranded[s]),queue_after=float(Q[s].sum()),boarded_by_class=B[s].tolist()))
            excess=arrival[:,:,i,:].sum(1)-gtrain.sum(1);final+=Q.sum((1,2))+excess.sum(1)
        external=arrival.sum(axis=(1,2,3));remaining=onboard.sum(axis=(1,2))
        if np.max(abs(external-delivered-remaining-final))>1e-5 or np.max(abs(remaining))>1e-6:raise ValueError('OD passenger conservation failed')
        directions.append([dict(external_arrivals=external[s],delivered=delivered[s],final_queues=final[s],remaining_onboard=remaining[s],transfers=transfer_total[s],max_load=maxload[s],Z1=z1[s],Z2=z2[s],events=events[s][x] if trace else []) for s in range(P)])
        components+=np.stack((z1,z2),axis=1)
        rawcoordinates+=3*P*k*n*(n-1)//2
    return components,directions,dict(direct_variables_lower_bound=exposed,exposed_events=eligible_events,source_boarding_coordinates=rawcoordinates,examples=examples)


from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def matching(data,starts,patterns):
    n=data['n']; off=np.asarray(data['offsets']); dwell=np.asarray(data['dwell'])
    counts=[len(s) for s in starts]; services=[]
    for x in range(2):
        a,b=data['short_sections'][x]
        for r,t in enumerate(starts[x]):
            short=bool(patterns[x][r]); first=a if short else 0; last=b if short else n-1
            services.append((x,r,short,t+off[x,first]-dwell[x,first],t+off[x,last],first,last))
    edges=[]
    for u,(x,r,short,aa,dd,first,last) in enumerate(services):
        for v,(y,s,other,bb,ee,origin,dest) in enumerate(services):
            # Both independent/mixed inequalities occur in 02. Retain their
            # intersection: equal service type, same physical turnaround point.
            if x==y or short!=other or last!=n-1-origin:continue
            gap=bb-dd
            if data['turn_min']-1e-9<=gap<=data['turn_max']+1e-9:
                edges.append((u,v))
    m=len(services)
    graph=csr_matrix((np.ones(len(edges)),([a for a,b in edges],[b for a,b in edges])),shape=(m,m))
    match=maximum_bipartite_matching(graph,perm_type='column')
    connections=[{'from':int(u),'to':int(v),'turn_time':services[int(v)][3]-services[u][4]} for u,v in enumerate(match) if v>=0]
    fleet=m-len(connections)
    # Unmatched short services use original source Eq18/19 depot/deadhead rule.
    pred={e['to'] for e in connections};succ={e['from'] for e in connections}
    depot=set(data['depot_stations'])
    actual=[]
    for u,s in enumerate(services):
        x,r,short,aa,dd,a,b=s
        physical=lambda i:i if x==0 else n-1-i
        s1=a if not short or u in pred or physical(a) in depot else 0
        s2=b if not short or u in succ or physical(b) in depot else n-1
        actual.append({'direction':x,'train':r,'short':short,'passenger_start':a,'passenger_end':b,
                       'physical_start':s1,'physical_end':s2,
                       'arrival_start':float(starts[x][r]+off[x,s1]-dwell[x,s1]),
                       'departure_end':float(starts[x][r]+off[x,s2])})
    return fleet,connections,actual


def start(t):
 # Last t services on each branch depart on turnbacks from the opposite initial t.
 assert t==10 or t==9
 j=np.arange(24);out=[]
 for shift in (2460,2760):
  jumps=shift-(24-t)*120
  out.append(30+j*120+np.maximum(0,jumps-np.maximum(24-t-j,0)*240))
 return out


def improve(d):
 probs=np.array([sc['probability']for sc in d['scenarios']])
 st=[x.tolist()for x in start(10)]
 patterns=[[1]*24]*2
 fleet,links,services=matching(d,st,patterns)
 assert fleet<=d['fleet_limit']
 n=d['n'];P=len(probs);C=d['capacity'];edges=np.array(d['slot_edges']);entries=[]
 # On short-only services the direct class is the only one that can board.
 for x,(a,b)in enumerate(d['short_sections']):
  arr=np.array([q['od_by_slot'][x]for q in d['scenarios']])
  on=np.zeros((P,24,n))
  for i in range(a,b):
   on[:,:,i]=0
   times=np.array(st[x])+d['offsets'][x][i]
   fractions=np.clip((times[:,None]-edges[:-1])/np.diff(edges),0,1)
   delta=np.diff(fractions,axis=0,prepend=np.zeros((1,len(edges)-1)))
   demand=np.einsum('ptz,jt->pjz',arr[:,:,i,:],delta,optimize=False)
   q=np.zeros((P,n))
   for j in range(24):
    q[:,i+1:b+1]+=demand[:,j,i+1:b+1]
    room=np.maximum(0,C-on[:,j,:].sum(axis=1))
    cumulative=np.cumsum(q,axis=1)
    bds=np.minimum(room[:,None],cumulative)
    board=np.minimum(q,np.maximum(0,np.diff(bds,axis=1,prepend=0)))
    every=np.flatnonzero((q.sum(1)>room+1e-8)&(room>1e-8))
    for s in every:
     entries.append(dict(scenario=int(s),direction=x,station=i,train=j,by_class=[board[s].tolist(),[0]*n,[0]*n]))
    q-=board;on[:,j]+=board
 plan=dict(departures=st,short_patterns=patterns,services=services,connections=links,fleet_used=fleet,boarding_rule="proportional",boarding_overrides=entries)
 z,_,_=rail_batch(d,st,patterns,'proportional',entries)
 costs=(np.column_stack((z,np.full(P,fleet)))/np.array(d['normalizers']))@np.array(d['weights'])/sum(d['weights'])
 obj=float(probs@costs)
 return {'rail_boarding_plan':pack_rail(plan),'objective_value':obj}
