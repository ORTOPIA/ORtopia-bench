"""P0508-large: concurrent service with a queue inside each group.

Partition each zone into groups of m. In one group, k members receive
the same y=x/k simultaneously. At any active member's event, replace
that member by the front of the waiting queue and move the member to
the back. Events at inactive members have no effect. Work and payments
use pre-event roles. Total group resources are x in all histories.

Put q=m-k, p=k/(k+4). For each agent i the active promise is
A_i=beta_i*y/(1-p^q), and promise at waiting position j is A_i*p^j.
The active member's own jump costs exactly beta_i*y; all other events
leave their active promise unchanged. Pay A_i+(beta_i-1)*y/4 while
active. A waiting member advances at rate k/4 so their promise solves
W_j=k/4*(W_(j-1)-W_j) with zero payment and zero own jump loss. All
rates are nonnegative. Bounded promises ensure transversality. Only the
active-role promise ceiling and site capacity can bind. The objective
is also checked via discounted active occupation, which is 4/(5-p^q)
for initially active members and this quantity times p^j for waiters.
All certificates use integer arithmetic with conservative rounding.
Universal upper: IR after the first own event requires W_i >= beta_i*x_i.
Thus x_i <= min(point_i,ceiling_i/beta_i). For any total price L and
zonal prices l_z<=L, the required initial promises in numerator units
are bounded below by L*T - sum_z (L-l_z)*zone_z
- sum_i (l_z - b_i)_+ u_i. Keep u_i rational, rounding only each
subtracted product upward. The price selection heuristic cannot invalidate
this inequality; its inputs are checked independently via integer sums.
"""
import os,sys,time,hashlib,math,json
from pathlib import Path
import numpy as np
B=2**20

def dual(d,a):
    T=d['flow_ticks'];K=d['agents_per_zone'];Z=d['zones']
    b=a['beta_numerator'].astype('i8');point=a['point_capacity_ticks'].astype('i8')
    ceil=a['promise_ceiling_ticks'].astype('i8')
    zone=a['zone_capacity_ticks'].astype('i8')
    numer=np.minimum(point*b,B*ceil)
    # Fine fixed-point capacities only select dual prices.
    Q=2**15
    cap=(numer*Q)//b
    rank=np.argsort(b.reshape(Z,K),axis=1)+np.arange(Z)[:,None]*K
    sc=cap[rank];cum=np.cumsum(sc,axis=1)
    supply=np.minimum(sc,np.maximum(0,zone[:,None]*Q-cum+sc))
    ids=np.argsort(b[rank].ravel())
    idx=np.searchsorted(np.cumsum(supply.ravel()[ids]),T*Q)
    assert idx<len(ids)
    L=int(b[rank.ravel()[ids[idx]]])
    pos=np.argmax(cum>=zone[:,None]*Q,axis=1)
    local=np.where(cum[:,-1]>=zone*Q,b[rank[np.arange(Z),pos]],L)
    local=np.minimum(local,L)
    return L,local

def bound(d,a,L,local):
    b=a['beta_numerator'].astype('i8');z=a['zone_capacity_ticks'].astype('i8')
    K=d['agents_per_zone'];T=d['flow_ticks']
    assert local.dtype.kind=='i' and local.shape==z.shape and 0<=local.min()<=local.max()<=L<=2*B
    assert b.min()>=B and b.max()<2*B and max(a['promise_ceiling_ticks'])<4000
    q=np.minimum(b*a['point_capacity_ticks'].astype('i8'),B*a['promise_ceiling_ticks'].astype('i8'))
    assert 0<=q.min() and q.max()<4000*B
    delta=np.maximum(0,np.repeat(local,K)-b)
    penalty=int(((delta*q+b-1)//b).sum())
    assert z.sum()<2**31 and min(z)>0
    dual=L*T-int((z*(L-local)).sum())-penalty
    return 6*B*T-dual


def construct(d,a,hb,stop):
    K=d['agents_per_zone'];Z=d['zones'];T=d['flow_ticks']
    b=a['beta_numerator'].astype('i8')
    cap=a['point_capacity_ticks'].astype('i8')
    w=a['promise_ceiling_ticks'].astype('i8')
    zone=a['zone_capacity_ticks'].astype('i8')
    best=None
    for m in (64,128,32,256):
        c=np.minimum(cap,(B*w*995)//(1000*b))
        rank=(np.argsort(c.reshape(Z,K),axis=1)+np.arange(Z)[:,None]*K).reshape(-1,m)
        g=np.take_along_axis(rank,np.argsort(b[rank],axis=1),axis=1).astype('i4')
        z=g[:,0]//K
        c0=cap[g].min(axis=1)
        bg=b[g]
        rel=((B*w[g])/bg).min(axis=1)
        levels=np.arange(m)[None,:]
        avg=bg.mean(axis=1)/B
        for slope in (0.,.25,.5,.75):
            low=.31;high=.44
            for _ in range(9):
                if best and time.monotonic()>stop:return best[1:]
                rate=(low+high)/2
                k=np.clip(np.rint(m*(rate*zone[z]/K/540-slope*(avg-1.49))),2,m-2).astype('i8')
                p=k/(k+4)
                qe=1-p**(m-k)
                limits=np.minimum(c0*k,np.floor(np.floor(rel*k+1e-9)*qe-1e-6)).astype('i8')
                costs=(bg*np.power(p[:,None],np.maximum(0,levels-k[:,None]+1))).sum(axis=1)/(qe*k)
                try:x=hb.allocate(costs,limits,z,zone,T)
                except ValueError as exc:
                    if 'cannot cover' not in str(exc):raise
                    low=rate
                    continue
                high=rate
                score=6-(costs@x)/(B*T)
                if best is None or score>best[0]:
                    best=score,g,k,x
                    print('candidate',m,rate,slope,score,flush=True)
    assert best
    return best[1:]

def replay(d,a,policy):
    T=d['flow_ticks'];K=d['agents_per_zone'];Z=d['zones']
    assert d['rho']==1 and d['lambda_effort']==d['agent_revenue']==.25
    assert d['principal_revenue']==6 and d['event_cost']==1
    b=a['beta_numerator'].astype('i8')
    g=policy['group_agents'];x=policy['service_ticks'];k=policy['active_count']
    m=g.shape[1]
    assert g.dtype.kind=='i' and x.dtype.kind=='i' and k.dtype.kind=='i'
    assert k.shape==x.shape==(len(g),) and 0<k.min()<=k.max()<m<=256
    assert x.min()>=0 and x.max()<4000*m and x.sum()==T
    assert np.array_equal(np.sort(g.ravel()),np.arange(d['agents']))
    assert np.all(g//K==g[:,0,None]//K)
    regional=np.zeros(Z,'i8');np.add.at(regional,g[:,0]//K,x)
    assert np.all(regional<=a['zone_capacity_ticks'])
    assert np.all(x<=k*a['point_capacity_ticks'][g].min(axis=1))
    bg=b[g]
    ceils=(B*a['promise_ceiling_ticks'][g].astype('i8')*k[:,None]//bg).min(axis=1)
    promises=0;cache={}
    for n,amount,coeff,ceiling in zip(k.tolist(),x.tolist(),bg.tolist(),ceils.tolist()):
        if n not in cache:
            q=m-n
            r=[n**j*(n+4)**(q-j) for j in range(q+1)]
            den=r[0]-r[-1]
            assert den>0 and all(4*r[j]==n*(r[j-1]-r[j]) for j in range(1,q+1))
            cache[n]=r,den
        r,den=cache[n]
        assert amount*r[0]<=ceiling*den
        # A_i coeff r[0]/den, own loss coeff 1, inactive r[j]/den.
        # Discounted pay plus event cost in a service period has
        # coefficient (4*r[0]+den)/(4*den), occupation 4*r[j]/(5*r[0]-r[-1]).
        required=sum(coeff[:n])*r[0]+sum(v*coef for v,coef in zip(r[1:],coeff[n:]))
        cash=(4*r[0]+den)*required
        assert cash==(5*r[0]-r[-1])*required
        # Round the cost of each group upwards before subtracting.
        promises+=(required*amount+den*n-1)//(den*n)
    low=6*B*T-promises
    up=bound(d,a,int(policy['global_price']),policy['zone_price'])
    assert low<=up
    return low,up,B*T

def main():
    n,fi,fo,seconds=sys.argv[1:]
    assert n=='P0508-large'
    root=Path(os.environ['OR_ROOT']);sys.path.insert(0,str(root/'hard'))
    import prevention508 as src,prevention508_bounds as hb
    end=min(float(os.getenv('OR_UNTIL','inf')),time.monotonic()+float(seconds))-20
    fi=Path(fi);fo=Path(fo)
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    job=json.loads((root/'jobs.json').read_bytes())[n]
    assert job['sha']==[sha(fi),sha(fi.with_name('data.npz'))]
    d=json.loads(fi.read_bytes())
    with np.load(fi.with_name('data.npz'),allow_pickle=False)as z:a=dict(z)
    assert all(src.structure(d,a).values())
    L,lp=dual(d,a)
    g,k,x=construct(d,a,hb,end)
    path=fo.parent/'policy.npz'
    np.savez(path,group_agents=g,active_count=k,service_ticks=x,global_price=L,zone_price=lp)
    with np.load(path,allow_pickle=False)as policy:lo,hi,den=replay(d,a,policy)
    result=dict(replay=True,inputs=job['sha'],lower_bound=f'{lo}/{den}',upper_bound=f'{hi}/{den}',
                method='Concurrent service with waiting queues and rational capacity dual prices',
                artifact_sha=sha(path),group_count=len(g),group_size=g.shape[1],active=int(k.sum()))
    fo.write_text(json.dumps(result))
    print(lo/den,hi/den,result,flush=True)
if __name__=='__main__':main()

