"""P0364-medium. Best-bound search over the finite policy action tree.
For any exact prefix, the lower envelope retains the exact observed
queues, pending travellers, exogenous backlog, and each signal's phase
and remaining red time. It relaxes future transfers and future density
targets; each junction may use its own admissible sequence of controls.
"""
from pathlib import Path
from fractions import Fraction
import heapq,itertools,time,json,sys,math
import numpy as np
from phase364 import automaton,grid
from traffic364 import Compact,pair,store
from beam364 import save

class Projection:
    def __init__(self,N,ev,deadline):
        self.N=N
        assert N.interval==10 and N.duration==80 and min(N.travel)==max(N.travel)==2
        assert N.A==4 and N.n==8 and min(N.capacity)>=2
        self.by=[[]for k in range(8)]
        cp=N.cp;d=np.zeros((N.m,80),np.int16)
        for t,rr in enumerate(ev[:-2]):
            for r in rr:d[r[0],t+2]+=1
        self.base=[]
        for k in range(8):
            # Exogenous departures just before this prefix cannot have
            # completed their first edge yet. Subtract these exact arrivals
            # from the virtual queue since the DP adds them at k and k+1.
            self.base.append([int(z)for z in -d[:,k*10:k*10+2].sum(axis=1)])
        for v,edges in enumerate(N.ins):
            phases=tuple(N.phase[e]for e in edges)
            assert len(phases)==len(set(phases)) and len(edges)in(2,3)
            ids,groups,arcs,masks=automaton(phases,cp['phase_min_duration'],cp['phase_max_duration'],
                cp['yellow_duration']+cp['all_red_duration'],N.case['completed_periodic_green_seconds'],10)
            C=np.array([N.capacity[e]for e in edges],dtype=np.int32)
            caps=tuple(map(int,np.minimum(C+5,18)))
            q,cost,strides=grid(caps)
            R=q.shape[1];val=np.zeros((len(ids),R),np.int16)
            places={state:j*R for state,j in ids.items()}
            if time.monotonic()>deadline-15:raise TimeoutError
            # A_e(s) >= min(C+R_e(s-1), all external demand through s)
            # since blocking reaches storage capacity. Hence post-step queue
            # at odd t is >= min(z(t),C-green(t-1)) where the nonnegative
            # virtual queue z receives all new direct demand after 2 seconds,
            # and uses every available release. Existing queued, incoming
            # and blocked demand are conservatively included at time zero.
            # At most one release occurs among t-2,t-1,t. Capping virtual
            # queues downwards is a monotone relaxation, not a guessed reset.
            for k in reversed(range(8)):
                dst=np.zeros((len(masks),R),np.int32)
                loss=np.zeros_like(dst)
                for i,e in enumerate(edges):
                    u,rev=np.unique(masks[:,i],return_inverse=True)
                    z=np.broadcast_to(np.arange(caps[i]+1,dtype='i4'),(len(u),caps[i]+1))
                    for t in range(10):
                        z=z+d[e,10*k+t]
                        if t%2==0:
                            green=((u>>(t//2))&1)[:,None]
                            z=np.maximum(z-green,0)
                    idx=(np.asarray(rev).reshape(-1,1),q[i][None,:])
                    loss+=np.minimum(z,C[i]-green)[idx].astype(np.int32)
                    dst+=(np.minimum(z,caps[i])[idx]*strides[i]).astype(np.int32)
                alt=loss[arcs[:,1]]+val[arcs[:,0,None],dst[arcs[:,1]]]
                val=np.minimum.reduceat(alt,groups,axis=0).astype(np.int16)
                self.by[k].append((places,[(int(e),int(c),int(s))for e,c,s in zip(edges,caps,strides)],memoryview(val.reshape(-1))))
            print('projected node',v,'states',R*len(ids),flush=True)
    def bound(self,k,st):
        if k==8:return 0
        q,back,pending,phase,started,until,nxt,prev=st
        count=self.base[k].copy()
        for w in pending:
            for row in w:count[row[0]]+=1
        t=10*k;score=0
        for i,(places,items,val)in enumerate(self.by[k]):
            key=(phase[i],t-started[i])if until[i]<0 else(nxt[i],t-until[i])
            pos=places[key]
            for e,cap,stride in items:
                z=count[e]+len(q[e])+len(back[e])
                assert z>=0
                pos+=stride*(z if z<cap else cap)
            score+=val[pos]
        return score

def enhance(sim,proj,bestfront,end,capacity=0):
    # Monotone integer buckets. Store just the action digits for deep
    # prefixes (eight bytes each), plus checkpoints at three decisions.
    # Reconstruct the prefix only when it is again the best open bound.
    from array import array
    N=sim.N
    root=sim.start();lo=proj.bound(0,root)
    incumbent=bestfront[0][0];discarded=10**9
    pool=[array('Q')for _ in range(incumbent+1)]
    pool[lo].append(1)
    cache={1:(root,{},0,())}
    leaves=[];ids=0;expanded=[0]*8;actions=sim.admissible
    lookup={a:i for i,a in enumerate(actions)}
    def retrieve(code):
        if code in cache:return cache[code]
        st,iv,score,path=retrieve(code>>4)
        a=actions[code&15];k=len(path);new=iv.copy()
        for ix,r,b in zip(sim.keys(st),sim.uniform[k],a):
            v,w=new.get(ix,(0,1))
            new[ix]=(max(v,r),w)if b else(v,min(w,r))
            assert new[ix][0]<new[ix][1]
        state=sim.transition(st,k,a)
        return state,new,score+sum(map(len,state[0])),path+(a,)
    open_count=1;bound=lo;nextlog=1<<19
    while open_count and time.monotonic()<end:
        while not pool[bound]:bound+=1
        if bound>=min(discarded,incumbent):break
        code=pool[bound].pop();open_count-=1
        state,limits,score,trace=retrieve(code)
        k=len(trace);expanded[k]+=1
        for child,updated,total,path in sim.branches(state,k,limits,score,trace):
            ids+=1
            v=max(bound,total+proj.bound(k+1,child))
            if k==7:
                assert v==total
                discarded=min(discarded,v)
                if total<incumbent:leaves=[(total,updated,path)];incumbent=total
                elif total==incumbent and len(leaves)<10000:leaves.append((total,updated,path))
            elif v<min(discarded,incumbent):
                digit=(code<<4)|lookup[path[-1]]
                if k<3:cache[digit]=(child,updated,total,path)
                pool[v].append(digit);open_count+=1
            else:discarded=min(discarded,v)
        if ids>=nextlog:
            print('frontier',open_count,'bounds',bound,discarded,'nodes',expanded,flush=True)
            nextlog+=1<<19
        if open_count>65000000:break
    if open_count:
        while not pool[bound]:bound+=1
        lower=min(discarded,bound)
    else:lower=discarded
    assert lower<=incumbent
    print('certified',lower,'first feasible',incumbent,'projected root',lo,'expansions',expanded,flush=True)
    rows=bestfront+leaves;rows.sort(key=lambda r:r[0])
    return lower,rows,dict(root_lower=lo,lower=lower,expanded=expanded,leaves=len(leaves),open_prefixes=open_count)

def solve(data,deadline):
    import solver
    params=data['completed_learning'];seeds=[params['seed']+50000+j for j in range(params['evaluation_episodes'])]
    assert len(seeds)==2
    N=solver.Network(data['experimental_scenarios'][0]);intern={};trials=[];bound=0;stats=[]
    sims=[Compact(N,N.demand(seed),seed,intern)for seed in seeds]
    for i,sim in enumerate(sims):
        until=time.monotonic()+(deadline-time.monotonic()-20)/(2-i)
        proj=Projection(N,sim.events,until)
        init,rows,counts=sim.collect(2,512,until-5,np.zeros(8,dtype=int))
        lo,r,summary=enhance(sim,proj,rows,until)
        bound+=lo;stats.append(summary);trials.append(r)
    winner,ok=pair(trials,deadline-6)
    out=dict(lower_bound=str(Fraction(bound,64)),method='Exact policy-prefix best-bound tree search with a temporal junction DP; cumulative flow and storage bounds also retained for every pruned subtree.')
    if winner:
        cost,traces,a,b=winner
        iv={k:(max(a.get(k,(0,1))[0],b.get(k,(0,1))[0]),min(a.get(k,(0,1))[1],b.get(k,(0,1))[1]))for k in a.keys()|b.keys()}
        assert cost>=bound
        out.update(upper_bound=save(data,N,seeds,intern,iv,traces[0]+traces[1],cost))
    store('projection.json',stats)
    return out
if __name__=='__main__':
    name,src,dest,budget=sys.argv[1:]
    assert name=='P0364-medium'
    store(dest,solve(json.loads(Path(src).read_bytes()),time.monotonic()+float(budget)-4))

