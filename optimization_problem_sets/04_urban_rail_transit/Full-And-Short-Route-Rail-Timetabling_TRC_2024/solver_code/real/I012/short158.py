"""P0158-real. Enumerate all minimum-fleet turnover patterns, then
bound passenger-km and queue losses at the affected segment prefixes.
A lower fleet count is impossible by the turn time windows. Plans using
more trains are bounded separately, over all service patterns.
"""
import itertools,json,time,math,sys
from pathlib import Path
import numpy as np
from rail158 import envelope,store

def run(data,deadline):
    import model_constraints as mc,solver_repaired as sr
    d=data;N=d['n'];k=len(d['departure_bounds'][0]);C=d['capacity']
    assert N==16 and k==27 and len(d['departure_bounds'][1])==k
    assert 0<=d['choice_k2']<=1 and d['choice_k1']>=0 and d['load_lb']>0
    assert d['underload_weight']>=0
    p=np.array([w['probability']for w in d['scenarios']])
    w=np.asarray(d['weights'])/sum(d['weights'])/np.asarray(d['normalizers'])
    assert p.min()>0 and w.min()>0
    bounds=np.asarray(d['departure_bounds']);t=bounds[:,:,1].copy()
    S=d['slot_edges'];arr=np.asarray([s['od_by_slot']for s in d['scenarios']])
    assert arr.min()>=0
    # Every possible connection into direction x has target-source rank
    # difference at least lag[x,type]. To realize K-minlag links in that
    # direction, each of the first K-minlag sources has exactly one
    # possible mate by descending induction on source rank.
    lag=np.full((2,2),k,dtype=int)
    for x,typ in itertools.product(range(2),repeat=2):
        for i,j in itertools.product(range(k),repeat=2):
            if bounds[x,j,1]-bounds[1-x,i,0]>=envelope(d,x,typ)-1.e-7:
                lag[x,typ]=min(lag[x,typ],j-i)
    assert lag.tolist()==[[15,15],[15,10]],lag.tolist()
    # Hence at 25 vehicles, 0[0..16] and 1[10..26] are short.
    # Also 1[i] = 0[i+15] for i=0..11. Only i=2..9 remain free.
    print('minimum lags',lag.tolist(),flush=True)
    records=[]
    for x in (0,1):
        A,B=d['short_sections'][x];inside=np.arange(N-1)
        inside=(inside>=A)&(inside<B)
        shifts=t[x,:,None]+np.asarray(d['offsets'][x])
        frac=np.clip((shifts[:,:,None]-S[:-1])/np.diff(S),0,1)
        all_od=np.einsum('uiq,pqij->puij',frac,arr[:,x])
        assert np.max(np.tril(all_od))<=1e-7
        # Segment flow can include all eligible demand at most once.
        # Class-II partial trips starting in the short section and going
        # beyond it may use a transfer on a short train; all other class-II
        # service requires a full boarding. Never count the same segment
        # before and after a transfer at beta.
        def flows(mat):return np.stack([mat[:,:,:c+1,c+1:].sum((2,3))for c in range(N-1)],axis=-1)
        direct=np.zeros_like(all_od);direct[:,:,A:B,A+1:B+1]=all_od[:,:,A:B,A+1:B+1]
        transfer=np.zeros_like(all_od);transfer[:,:,A:B,B+1:]=all_od[:,:,A:B,B+1:]
        ft=flows(transfer)*inside
        allf=flows(all_od);fd=flows(direct);other=allf-fd-ft
        records.append((inside,fd,other,ft,allf))

    C0=d['load_lb']*C
    xi=d['choice_k2']/(1+math.exp(-min(d['choice_k1'],700)))
    def loss(x,pt):
        inside,fd,other,ft,allf=records[x]
        if pt is None:
            return np.maximum(0.,(C0*np.arange(1,k+1)[:,None]-allf).max(axis=1)).sum(axis=1)
        short=np.array(pt,dtype=bool)
        last=np.maximum.accumulate(np.where(short,-1,np.arange(k)))
        first=np.where(short,k,np.arange(k))
        nxt=np.minimum.accumulate(first[::-1])[::-1]
        def via(z):
            return z[:,np.maximum(0,last)]*(last>=0)[None,:,None]
        before=via(ft)
        total=fd+via(other)+before+xi*np.maximum(0.,ft-before)*(nxt<k)[None,:,None]
        active=inside|~short[:,None]
        shortfall=np.maximum(0,(C0*np.cumsum(active,axis=0)-total).max(axis=1)).sum(axis=1)
        return shortfall+C0*np.sum(~active)
    def objective(fleet,pat):
        err=loss(0,None if pat is None else pat[0])+loss(1,None if pat is None else pat[1])
        return float(p@(w[0]*d['underload_weight']*err/C+w[2]*fleet))

    rows=[]
    for bits in itertools.product((0,1),repeat=8):
        pattern=[[1]*17+list(bits)+[1]*2,[1]*2+list(bits)+[1]*17]
        rows.append((objective(25,pattern),pattern))
    rows.sort()
    guard=objective(26,None)
    lower=math.floor((min(rows[0][0],guard)-1e-8)*1e9)/1.e9
    print('25 vehicle bound',rows[0][0],'26+ bound',guard,flush=True)
    store('minimum-fleet-bound.json',dict(lag=lag.tolist(),more_fleet=guard,pattern_bounds=rows))
    best=math.inf;winner=None
    # Uniform +30 shifts are compatible with matching; also try delayed
    # full trains to avoid unnecessary concentration at one service.
    for i,(lb,pat) in enumerate(rows):
        if time.monotonic()>deadline-20 or lb>=best:break
        st=t.tolist();fleet,links,svc=sr.matching(d,st,pat)
        if fleet!=25:continue
        comp,_,_=mc.rail_batch(d,st,pat,'proportional',population=arr)
        cost=float(p@(comp@w[:2]+w[2]*fleet));assert cost+1e-6>=lb
        if cost<best:
            best=cost;winner=st,pat,svc,links,fleet
            print(i,'value',best,'bound',lower,'width',(best-lower)/best,flush=True)
    if winner is None:return dict(lower_bound=lower)
    st,pat,svc,links,fleet=winner
    comp,directions,_=mc.rail_batch(d,st,pat,'proportional',trace=True)
    sols=[]
    for z,s in enumerate(d['scenarios']):
        group=comp[z].tolist()+[fleet]
        sols.append(dict(name=s['name'],probability=s['probability'],objective_value=float(group@w),components=group,directions=[directions[x][z]for x in (0,1)]))
    result=dict(departures=st,short_patterns=pat,services=svc,connections=links,fleet_used=fleet,boarding_rule='proportional',
                boarding_overrides=[],scenario_solutions=sols,objective_value=best)
    check=mc.check_solution(d,result)
    assert check['passed'],check
    store('candidate.json',result);store('validation.json',check)
    return dict(lower_bound=lower,upper_bound=max(best,float(check['objective_recomputed']))+1e-10)
def main():
    name,src,dest,budget=sys.argv[1:];assert name=='P0158-real'
    res=run(json.loads(Path(src).read_bytes()),time.monotonic()+float(budget)-5)
    res.update(method='All 256 minimum-fleet pattern pairs by rank-tight turnover matching, OD class prefix cut bounds and original rail replay.')
    store(dest,res)
if __name__=='__main__':main()

