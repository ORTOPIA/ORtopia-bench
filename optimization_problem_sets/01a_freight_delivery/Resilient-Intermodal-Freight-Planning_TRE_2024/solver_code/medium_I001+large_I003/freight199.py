"""P0199 common-terminal freight projection, integer-cost dynamic program.

Lower proof: split first-stage fleet cost by the scenario probabilities,
charge only the scenario's own used fleet, drop delay and consolidation
(nonnegative), and project to a single commodity on two modes. At a node
the minimum number of transfers is the excess incoming flow of one mode,
since fresh local supply can enter either mode. This never exceeds the sum
of original transfer counts. Preparations are individually unaffordable.
Ignore every disruption. Main-line capacity is cumulative origin demand.
For any recovered shortcut carrying flow above nominal, drop the excess
from origin-to-terminal paths and reassign it to lost sales. Its cost is
at most .5*5*400 < 5000. This removes all recovery actions without raising
the relaxed objective. With fleets fixed, the result is a min-cost flow:
split nodes into modes, allow local supplies to use either mode or be lost,
and add priced exchanges. Capacities are integral, hence it has an integral
optimum even if original order flows were continuous. The DP exactly solves
this relaxed fixed-charge network. A separate decomposition into orders
and full scenario replay give an independent upper bound.
"""
import sys,json,time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
S=10000
def unit(x):
    t=x*S
    assert t.denominator==1
    return int(t)
def q(x):return F(str(x))

def project(data,deadline):
    d=data['completed_model'];nodes=d['nodes'];arcs=d['arcs'];orders=d['orders'];K=len(orders)
    assert len(nodes)==K+1 and len(arcs)==2*K-1 and len(set(nodes))==K+1
    assert sum(q(s['probability'])for s in d['scenarios'])==1 and min(s['probability']for s in d['scenarios'])>=0
    assert d['budget']<20000 and d['delay_cost']>=0
    c=q(d['carbon_price']);lost=unit(q(d['lost_cost']));change=unit(q(d['transfer_cost'])+c*q(d['transfer_emission']))
    qty=[v['quantity'] for v in orders]
    assert all(type(z)is int and 0<z<=10 for z in qty)
    assert all(v['origin']==nodes[i]and v['destination']==nodes[-1]for i,v in enumerate(orders))
    toll=[];fare=[];cap=[];veh=[]
    for e,a in enumerate(arcs):
        i=e%K
        assert (a['origin'],a['destination'])==(nodes[i],nodes[i+1+int(e>=K)])
        assert a['mode']==('Rail' if e<K and i%2 else 'Road')
        dist=q(a['distance'])
        toll.append(unit(q(a['fixed_cost'])+dist*q(a['road_vehicle_externality'])))
        fare.append(unit(q(a['variable_cost'])+dist*(c*q(a['emission'])+q(a['social_per_unit']))))
        cap.append(a['capacity']);veh.append(a['vehicle_capacity'])
        assert q(a['consolidation_cost'])+c*q(a['consolidation_emission'])>=0
        assert type(cap[e])is int and type(veh[e])is int and veh[e]>0
        if e<K:assert cap[e]>=sum(qty[:e+1])
        else:assert 0<cap[e]<=5 and cap[e]*lost<2*5000*S
    assert min(toll+fare+[lost,change])>=0
    assert all(v>=0 for s in d['scenarios']for v in s['reduction'].values())
    # If pure variable path cost alone exceeds lost cost, an entire
    # source can be reassigned to lost sales, freeing capacity for free.
    best=[0]*(K+1)
    for i in reversed(range(K)):
        best[i]=best[i+1]+fare[i]
        if i+2<=K:best[i]=min(best[i],best[i+2]+fare[K+i])
    first=next((i for i in range(K)if best[i]<lost),K)
    INF=10**14
    def arc(e,x):
        if e>=len(arcs):return 0
        return x*fare[e]+((x+veh[e]-1)//veh[e])*toll[e]
    # F[h,b,r]: h units served by earlier sources, b skipping i,
    # r arriving at i on the preceding shortcut. Normal incoming h-b-r.
    D=np.zeros((1,1,1),dtype=np.int64)
    history=[]
    for i in range(first,K):
        if time.monotonic()>deadline-8:raise TimeoutError
        B=D.shape[1];T=cap[K+i]+1 if i<K-1 else 1
        if i%2==0:
            normal=(np.arange(len(D))[:,None,None]-np.arange(B)[None,:,None]-np.arange(D.shape[2])[None,None,:])
            D=D+np.maximum(0,normal)*change
        R=D.argmin(axis=2).astype('u1');m=D.min(axis=2)
        h=np.arange(len(D)+qty[i])[:,None,None];s=np.arange(T)[None,:,None];b=np.arange(B)[None,None,:]
        flow=h-b-s
        edge=arc(i,np.maximum(flow,0))+arc(K+i,s)
        Z=np.full(flow.shape,INF,dtype=np.int64);pred=np.zeros(flow.shape,dtype='u1')
        for p in range(qty[i]+1):
            f=slice(p,p+len(D))
            delta=m[:,None,:]-p*lost
            if i%2:delta=delta+change*np.maximum(0,flow[f]-p)
            better=delta<Z[f]
            pred[f][better]=p
            np.minimum(delta,Z[f],out=Z[f])
        D=np.where(flow<0,INF,Z+edge)
        history.append((R,pred))
    pos=np.unravel_index(D.argmin(),D.shape)
    objective=int(D[pos])+sum(qty)*lost
    h,b,r=map(int,pos);supply=[0]*K;skip=[0]*K
    for i in reversed(range(first,K)):
        R,pred=history[i-first];p=int(pred[h,b,r]);skip[i]=b;supply[i]=p
        h-=p;b=r;r=int(R[h,b])
    assert (h,b,r)==(0,0,0)
    print('suffix',first,'of',K,'units',sum(supply),'value',objective/S,flush=True)
    return F(objective,S),supply,skip

def decompose(data,supply,skip,seed):
    # Construct an order allocation, using the aggregate flow as-is.
    # On a rail departure match incoming road freight to the road shortcut
    # before putting fresh supply on it. Subset DP favours unsplit orders.
    rng=np.random.default_rng(seed)
    K=len(supply);flow=np.zeros((K,2*K-1));waiting=[{} for _ in range(K+1)]
    def split(a,req):
        if not req:return {}
        states={0:{}}
        indices=list(a)
        if seed:rng.shuffle(indices)
        for k in indices:
            for value,z in list(states.items()):
                v=value+a[k]
                if v<=req and v not in states:states[v]={**z,k:a[k]}
            if req in states:return states[req]
        rem=req-max(states);choice=states[max(states)]
        for k in indices:
            if k not in choice and a[k]>=rem:return {**choice,k:rem}
        raise AssertionError()
    for i in range(K):
        cur=waiting[i];fresh=supply[i];p=skip[i];into=sum(cur.values())
        if i%2:
            over=split(cur,min(p,into))
            if p>into:over[i]=p-into
        if fresh:cur[i]=fresh
        if i%2==0:over=split(cur,p)
        for k,v in cur.items():
            y=over.get(k,0);x=v-y;assert x>=0 and y>=0
            if x:
                flow[k,i]=x
                waiting[i+1][k]=waiting[i+1].get(k,0)+x
            if y:
                flow[k,K+i]=y
                waiting[i+2][k]=waiting[i+2].get(k,0)+y
    assert sum(waiting[K].values())==sum(supply)
    return flow

def main():
    import freight_corridor as fc
    name,src,dest,budget=sys.argv[1:];deadline=time.monotonic()+float(budget)-5
    assert name.startswith('P0199-')
    data=json.loads(Path(src).read_bytes());d=data['completed_model']
    bound,supply,skip=project(data,deadline)
    ax=fc.freight_axes(data);sc=d['scenarios'];best=None
    for seed in range(20):
        if time.monotonic()>deadline-8:break
        flow=decompose(data,supply,skip,seed)
        if seed==0:
            print('affected loads',[(k,float(flow[:,int(k)].sum()),(1-v)*ax['cap'][int(k)])for s in sc for k,v in s['reduction'].items()],flush=True)
        cand=fc.freight_policy(data,ax,[flow]*len(sc),[{}for s in sc],{})
        if best is not None and cand['objective']>=best['objective']:continue
        replay=fc.freight_check(data,cand)
        if not replay['passed']:
            print('candidate rejected',str(replay)[:360],flush=True);break
        ub=float(replay['recomputed_objective'])
        print('upper',ub,'relative width',1.-float(bound)/ub,flush=True)
        assert ub+1e-6>=float(bound)
        best=cand
        if ub<=float(bound):break
    result=dict(lower_bound=str(bound),
                method='Exact integer-cost common-terminal network relaxation, with fleet sharing relaxed and both modes and transfers retained. Replayed complete freight candidate separately.')
    if best:
        Path('candidate.json').write_text(json.dumps(best,allow_nan=False))
        result['upper_bound']=best['objective']
    Path(dest).write_text(json.dumps(result,allow_nan=False))
if __name__=='__main__':main()

