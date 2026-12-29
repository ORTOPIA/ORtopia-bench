"""P0364 exact signal automaton lower bound. Each junction retains all
minimum/maximum green durations, physical red clearance, periodic phase,
and action change epochs. Relax the choice of density-maximizing approach
and allow independent controls. Bound arrivals conservatively by direct
traffic (no transfer arrivals), with mandatory filling when storage allows.
"""
from functools import lru_cache
import json,math,time,sys
import numpy as np
from pathlib import Path
from fractions import Fraction as F
if __name__ == '__main__':
    here = Path(__file__).resolve().parents[2]
    sys.path[:0] = [str(here), str(here/'small_I001+medium_I001')]
from traffic364 import store,exp_lower

@lru_cache(None)
def automaton(phases,low,high,Y,period,H):
    ids={};edges=[];nodes=[];groups=[]
    def index(x):
        if x not in ids:ids[x]=len(ids);nodes.append(x)
        return ids[x]
    for p in range(4):index((p,0))
    masks={}
    def arcs(p,t,z,r,w):
        if r==H:
            key=tuple(sum(1<<j for j,g in enumerate(w)if g==ph)for ph in phases)
            yield index((p,t)),masks.setdefault(key,len(masks))
            return
        def nextstep(pc,tc,open_phase):
            return arcs(pc,tc+1,z,r+1,w if r%2 else w+(open_phase,))
        if t<0:yield from nextstep(p,t,-1)
        elif t>=high:
            for pc in phases:
                if pc!=p:yield from nextstep(pc,-Y,-1)
        elif t>=low and ((z<0 and t>=period) or (z>=0 and z!=p)):
            yield from nextstep((p+1)%4 if z<0 else z,-Y,-1)
        else:yield from nextstep(p,t,p)
    for p,t in nodes:
        group=set()
        for z in (-1,)+phases:group.update(arcs(p,t,z,0,()))
        assert group
        groups.append(len(edges));edges.extend(sorted(group))
    return ids,np.array(groups),np.array(edges),np.array(list(masks))
@lru_cache(None)
def grid(caps):
    size=np.array(caps)+1
    q=np.indices(size,dtype=np.int16).reshape(len(size),-1)
    cost=q.sum(axis=0,dtype=np.int32)
    return q,cost,np.array([math.prod(size[i+1:])for i in range(len(caps))])
def local(N,events,maxq=10,deadline=math.inf):
    cp=N.cp;H=N.interval;T=N.duration
    assert H==10 and T%2==0 and all(e['lanes']==1 for e in N.edges)
    direct=np.zeros((N.m,T),np.int16)
    for t,batch in enumerate(events):
        for rt in batch:
            e=rt[0];v=t+N.travel[e]
            if v<T:direct[e,v]+=1
    # On an edge of capacity C and transit time L, cumulative admissions
    # B(s) >= min(B(s-1)+D(s), C+R(s-1)) where R is cumulative releases.
    # Subtract R(s+L); at most ceil(L/2) releases occur in [s,s+L).
    # Thus queue >= max(0,min(previous+D,C-ceil(L/2))-current_release).
    # Use any smaller nonnegative cap to bound the finite state space.
    direct=direct.reshape(N.m,T//H,H)
    sample=T//H
    answer=[]
    for v,edges in enumerate(N.ins):
        if time.monotonic()>deadline-10:raise TimeoutError
        phases=tuple(N.phase[e]for e in edges);assert len(phases)==len(set(phases))
        ids,groups,arcs,masks=automaton(phases,cp['phase_min_duration'],cp['phase_max_duration'],
            cp['yellow_duration']+cp['all_red_duration'],N.case['completed_periodic_green_seconds'],H)
        caps=tuple(max(0,min(maxq,N.capacity[e]-(N.travel[e]+1)//2))for e in edges)
        q,cost,stride=grid(caps)
        # For every inbound movement, green mask, sample number and initial
        # queue, tabulate an exact optimistic queue update. The clipped
        # Lindley recurrence is monotone even when service is blocked.
        tables=[];indices=[]
        for k,e in enumerate(edges):
            vals,idx=np.unique(masks[:,k],return_inverse=True)
            w=np.broadcast_to(np.arange(caps[k]+1,dtype=np.int16),(sample,len(vals),caps[k]+1))
            for t in range(H):
                w=np.minimum(caps[k],w+direct[e,:,t,None,None])
                if t%2==0:w=np.maximum(0,w-((vals>>(t//2))&1)[None,:,None])
            tables.append((w*stride[k]).astype(np.int32))
            indices.append(np.asarray(idx).reshape(-1,1))
        val=np.zeros((len(groups),len(cost)),np.int32)
        for j in reversed(range(sample)):
            dst=sum(tab[j][indices[k],q[k][None,:]]for k,tab in enumerate(tables))
            val=np.minimum.reduceat((val+cost)[arcs[:,0,None],dst[arcs[:,1],:]],groups,axis=0)
        answer.append(int(val[ids[(v%4,0)],0]))
    return answer

def run(data,deadline):
    import solver
    c,=data['experimental_scenarios'];N=solver.Network(c)
    params=data['completed_learning'];seeds=[params['seed']+50000+j for j in range(params['evaluation_episodes'])]
    total=0;details=[]
    for seed in seeds:
        ev=N.demand(seed)
        a=local(N,ev,4 if N.A>4 else 12,deadline)
        base=int(exp_lower(N,ev).sum())
        score=max(sum(a),base)
        total+=score;print('seed',seed,'phase lower',sum(a),'conservation lower',base,flush=True)
        details.append(dict(seed=seed,independent_phase=a,conservation=base))
    denom=N.A*len(seeds)*(N.duration//N.interval)
    store('phase-lower.json',dict(episodes=details,numerator=total,denominator=denom))
    out=dict(lower_bound=str(F(total,denom)),method='Independent signal automata with mandatory switch, periodic mode, finite storage and green clearance, plus direct-arrival conservation.')
    if N.A==2 and N.duration>100:
        import beam364
        try:out.update(beam364.optimize(data,N,seeds,deadline))
        except Exception:
            import traceback;traceback.print_exc()
    return out
if __name__=='__main__':
    name,src,dest,budget=sys.argv[1:]
    assert name.startswith('P0364-')
    store(dest,run(json.loads(Path(src).read_bytes()),time.monotonic()+float(budget)-4))

