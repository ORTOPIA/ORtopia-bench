"""Capacitated multitrip insertion and randomized ruin/recreate. Wall clock charged by run.py."""
import os,functools,gzip,itertools,json,random,time
from pathlib import Path
root=Path(__file__).resolve().parent
param=json.loads((root/'instance.json').read_bytes())
p=[None]+json.loads((root/'cohort.json').read_bytes())['points'];r=json.loads(gzip.decompress((root/'roads.json.gz').read_bytes()));dist=r['distance_dm'];t=r['duration_ds']
n=len(p);demand=[0];prize=[0.];must=[];constant=0
for i,b in enumerate(p[1:],1):
    f=b['fill_pct'];h={int(k):v for k,v in b['increment_pct_counts'].items()};ns=sum(h.values())
    slack=100-f
    if slack*ns<sum(k*v for k,v in h.items()):must.append(i)
    demand.append(b['capacity_l']*f//100)
    skip=135*sum(v for k,v in h.items() if k>=slack)/ns if slack else 135.
    # All observed daily increments strictly below 100%, so post-empty risk is zero.
    assert max(h)<100
    visit=45 if slack==0 else 0.
    prize.append(skip-visit);constant+=skip
cand=[i for i in range(1,n) if prize[i]>0 or i in must]
H=param['shift_seconds']*10;cap=param['capacity_loose_l']
def elapsed_energy(path):
    track=(0,*path,0)
    ds=1800*len(path)+7200+sum(t[i][j] for i,j in zip(track,track[1:]))
    dm=sum(dist[i][j] for i,j in zip(track,track[1:]))
    return ds,ds/1500+dm*.00006
@functools.lru_cache(maxsize=65000)
def trip(path):return elapsed_energy(path)
def allocate(times):
    total=sum(times)
    if total<=H:return [0]*len(times),1
    if total>2*H:return None,0
    for mask in range(1,1<<(len(times)-1)):
        a=sum(h for k,h in enumerate(times) if mask>>k&1)
        if a<=H and total-a<=H:return [(mask>>k)&1 for k in range(len(times))],2
    return None,0
def score(rt):
    if not rt:return constant
    values=[trip(tuple(z)) for z in rt];assign,k=allocate([v[0] for v in values])
    if not k:return 1e9
    return constant+sum(v[1] for v in values)+18*k-sum(prize[j] for z in rt for j in z)
def options(rt,i):
    for k,z in enumerate(rt):
        if sum(demand[j] for j in z)+demand[i]>cap:continue
        for pos in range(len(z)+1):
            yield rt[:k]+[z[:pos]+[i]+z[pos:]]+rt[k+1:]
    yield rt+[[i]]
rng=random.Random(int(os.getenv('ORTOPIA_ROUTE_SEED','497')))
def insert(rt,seq):
    value=score(rt)
    pending=[i for i in seq if i in must]
    # Regret-2 repair chooses the most expensive missed insertion.
    while pending:
        candidates=[]
        for i in pending:
            trials=sorted(((score(t),idx,t) for idx,t in enumerate(options(rt,i))),key=lambda z:z[0])
            if trials[0][0]>=1e9:continue
            regret=trials[min(1,len(trials)-1)][0]-trials[0][0]
            candidates.append((-regret,trials[0][0],i,trials[0][2]))
        if not candidates:return None
        _,value,i,rt=min(candidates);pending.remove(i)
    for i in [z for z in seq if z not in must]:
        trial=min(options(rt,i),key=score);v=score(trial)
        if v<value-1e-8 or i in must:
            if v>=1e9:return None
            rt,value=trial,v
    return rt
def local(rt):
    val=score(rt)
    for _ in range(3):
        improved=False
        order=[i for z in rt for i in z];rng.shuffle(order)
        for i in order:
            part=[[j for j in z if j!=i] for z in rt];part=[z for z in part if z]
            trials=options(part,i)
            best=min(trials,key=score)
            if i not in must and score(part)<score(best):best=part
            v=score(best)
            if v<val-1e-8:rt,val,improved=best,v,True
        if not improved:break
    return rt
# P0497-real. Recheck the existing plan, then jointly optimize the two
# asymmetric depot tours, their assignment of movable stops and dropped bins.
import numpy as np
end27=float(os.environ['DEADLINE'])-25
required27=set(must)
ids27={b['id']:i for i,b in enumerate(p) if b}
if len(ids27)!=n-1 or (param['truck_count'],param['bin_service_seconds'],param['unload_seconds'],param['fixed_eur'],param['per_hour_eur'],float(param['per_km_eur']),param['overflow_eur'],param['emergency_eur'])!=(2,180,720,18,24,0.6,45,90):
    raise ValueError('Unexpected P0497-real schema')
def audit27(trucks):
    seen=set()
    if not 1<=len(trucks)<=2: raise ValueError('truck count')
    total=18*len(trucks)
    for routes in trucks:
        if not 1<=len(routes)<=param['disposal_occurrences_per_truck']: raise ValueError('trip count')
        shift=0
        for z in routes:
            if not z or len(set(z))!=len(z) or seen.intersection(z): raise ValueError('invalid or repeated collection')
            if sum(p[i]['capacity_l']*p[i]['fill_pct'] for i in z)>100*cap: raise ValueError('capacity')
            seen.update(z)
            ds,eur=elapsed_energy(z)
            shift+=ds
            total+=eur
        if shift>H: raise ValueError('shift')
    for i in range(1,n):
        b=p[i];h={int(k):v for k,v in b['increment_pct_counts'].items()}
        s=100-b['fill_pct'];ns=sum(h.values())
        if i in seen:
            total+=45*(s==0)
        else:
            if s*ns<sum(k*v for k,v in h.items()): raise ValueError('required visit missing')
            total+=135*sum(v for k,v in h.items() if k>=s)/ns
    return total
seed27=json.loads((root/'solution.json').read_bytes())
trucks27=[[[ids27[v] for v in z] for z in truck] for truck in seed27['trips_by_truck']]
val=audit27(trucks27)
best=[z for truck in trucks27 for z in truck]
if abs(val-seed27['objective_eur'])>1e-7 or abs(val-score(best))>1e-7: raise ValueError('seed objective mismatch')
print('Verified seed EUR',val,flush=True)
iters=0
def save27(rt):
    global val,best
    v=score(rt)
    if v>=val-1e-8:return v
    assignment,count=allocate([trip(tuple(z))[0] for z in rt])
    groups=[[z for j,z in enumerate(rt) if assignment[j]==k] for k in range(count)]
    actual=audit27(groups)
    if abs(actual-v)>1e-7: raise ValueError('objective mismatch')
    tours=[[[p[i]['id'] for i in z] for z in truck] for truck in groups]
    doc=dict(status='feasible',global_optimality_proved=False,trips_by_truck=tours,objective_eur=actual,iterations=iters)
    temp=root/'solution.tmp';temp.write_text(json.dumps(doc,indent=2)+'\n');temp.replace(root/'solution.json')
    val=actual;best=rt[:]
    print('improved',val,'iteration',iters,flush=True)
    return v
# All directed road costs are integral in units of 1/150000 EUR.
cost27=np.asarray(t,dtype=np.int64)*100+np.asarray(dist,dtype=np.int64)*9
@functools.lru_cache(maxsize=16)
def layers27(m):
    masks=np.arange(1<<m,dtype=np.int32)
    sizes=np.zeros(len(masks),dtype=np.int8)
    for j in range(m):sizes+=(masks>>j)&1
    return [[masks[(sizes==k)&((masks&(1<<j))!=0)] for j in range(m)] for k in range(2,m+1)]
def table27(fixed,moving):
    pts=fixed+moving;m=len(pts);u=len(moving)
    ix=np.array(pts)
    mat=cost27[np.ix_(ix,ix)];from0=cost27[0,ix];to0=cost27[ix,0]
    dp=np.full((1<<m,m),10**14,dtype=np.int64)
    for j in range(m):dp[1<<j,j]=from0[j]
    for layer in layers27(m):
        for j,rows in enumerate(layer):
            dp[rows,j]=(dp[rows^(1<<j)]+mat[:,j]).min(axis=1)
    masks=((np.arange(1<<u,dtype=np.int32)+1)<<len(fixed))-1
    amount=np.full(1<<u,sum(demand[i] for i in fixed))
    add=np.full(1<<u,4.8+sum(1.2-prize[i] for i in fixed))
    for j,i in enumerate(moving):
        bit=(np.arange(1<<u)>>j)&1
        amount+=bit*demand[i];add+=bit*(1.2-prize[i])
    v=(dp[masks]+to0).min(axis=1)/150000+add
    v[amount>cap]=1e12
    def decode(index):
        mask=int(masks[index]);order=[];last=to0
        while mask:
            j=int((dp[mask]+last).argmin())
            order.append(pts[j]);last=mat[:,j];mask^=1<<j
        return order[::-1]
    return v,decode
def change27(rt,k,l,A,B,extra):
    F=[i for i in rt[k] if i not in A];G=[i for i in rt[l] if i not in B]
    shared=A+B+extra
    if not F or not G or max(len(F),len(G))+len(shared)>16:return rt
    v,dec=table27(F,shared)
    w,dec2=table27(G,shared)
    # For the second trip allow any subset of the remaining optional bins.
    take=np.arange(len(w))
    for j,i in enumerate(shared):
        if i in required27:continue
        y=np.arange(len(w));y=y[(y&(1<<j))!=0];z=y^(1<<j)
        q=y[w[z]<w[y]];w[q]=w[q^(1<<j)];take[q]=take[q^(1<<j)]
    costs=v+w[::-1]
    ranks=np.argsort(costs)[:12].tolist()
    if iters>400 and rng.random()<.18:
        pick=rng.randrange(1,7)
        if costs[ranks[pick]]<costs[ranks[0]]+4:
            ranks.insert(0,ranks.pop(pick))
    for h in ranks:
        if costs[h]>=1e10:break
        test=rt[:];test[k]=dec(h);test[l]=dec2(take[-h-1])
        if save27(test)<1e9:return test
    return rt
rt=best[:]
for k,z in enumerate(rt):
    if len(z)<=16 and time.time()<end27:
        _,recover=table27(z,[])
        test=rt[:];test[k]=recover(0)
        if save27(test)<score(rt):rt=test
while time.time()<end27:
    iters+=1
    k,l=rng.sample(range(len(rt)),2)
    if iters<30:k,l=1,rng.choice([0,2,3,4])
    unused=[i for i in cand if not any(i in z for z in rt)]
    def insertion27(i,z):
        return min(cost27[a,i]+cost27[i,b]-cost27[a,b] for a,b in zip([0]+z,z+[0]))/150000+1.2
    def choices27(a,b,count):
        def benefit(i):
            pos=a.index(i)
            u=a[pos-1] if pos else 0;v=a[pos+1] if pos+1<len(a) else 0
            removal=(cost27[u,i]+cost27[i,v]-cost27[u,v])/150000+1.2
            return min(insertion27(i,b),prize[i] if i not in required27 else 1e6)-removal+rng.expovariate(.25)
        return sorted(a,key=benefit)[:count]
    limit=15 if iters%8 else 16
    x=min(len(unused),rng.choice([1,2,2,3]),limit-max(len(rt[k]),len(rt[l]))-1)
    if x<0:continue
    extra=sorted(unused,key=lambda i:min(insertion27(i,rt[k]),insertion27(i,rt[l]))-prize[i]+rng.expovariate(.33))[:x]
    A=choices27(rt[k],rt[l],limit-len(rt[l])-x)
    B=choices27(rt[l],rt[k],limit-len(rt[k])-x)
    rt=change27(rt,k,l,A,B,extra)
    if iters<=400 and iters%20==0:rt=best[:]
    if iters>400 and iters%60==0:
        rt=best[:]
        if iters%120 and len(rt)==5:
            possible=[i for i in cand if all(i not in z for z in rt)]
            if possible:rt.append([min(possible,key=lambda i:trip((i,))[1]-prize[i])])
    if len(rt)==6 and iters%60<20:
        k=rng.choice([1,4,3,1]);l=5
        if len(rt[k])<14 and len(rt[l])<14:
            A=choices27(rt[k],rt[l],min(6,len(rt[k])-1,14-len(rt[l])))
            B=choices27(rt[l],rt[k],min(4,len(rt[l])-1,14-len(rt[k])))
            extra=sorted([i for i in cand if all(i not in z for z in rt)],key=lambda i:insertion27(i,rt[k])-prize[i]+rng.expovariate(.5))[:2]
            rt=change27(rt,k,l,A,B,extra)
print('feasible objective EUR',val,'iterations',iters)
