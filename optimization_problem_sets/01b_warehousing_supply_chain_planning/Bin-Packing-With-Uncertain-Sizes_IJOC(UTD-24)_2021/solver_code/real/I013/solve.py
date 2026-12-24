import json,math
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter
c=json.loads(Path('instance.json').read_bytes())
def write(name,a):Path(name).write_text(json.dumps(a,allow_nan=False))
def emit(lo,hi,method,**d):
    assert lo<=hi and math.isfinite(lo) and math.isfinite(hi)
    write('solution.json',dict(lower_bound=lo,upper_bound=hi,method=method,**d))

import numpy as np,os,time,random
rng=random.Random(29); deadline=min(time.time()+520,float(os.environ['DEADLINE'])-6)
arr,cert=json.loads(Path('seed.json').read_bytes())
D=np.array([r[3]for r in c['items']],np.int64);C=np.array([r[1]for r in c['bins']],np.int64)
n,m=len(D),len(C)
assert c['risk']=={'allowed_violations_per_bin':1,'probability_denominator':12,'probability_numerators':[1]*12}
loads=np.zeros((m,12),np.int64)
np.add.at(loads,arr,D)
members=[set()for _ in range(m)]
for i,j in enumerate(arr):members[j].add(i)
assert np.max((loads>C[:,None]).sum(axis=1))<=1
# Recompute integer dual from all tasks; for any assigned bin, choose
# the row omitting its allowed violated window.
W=cert['weight_numerators'];den=cert['denominator']
assert len(W)==12 and all(len(w)==12 and min(w)>=0 and w[j]==0 and sum(w)==den for j,w in enumerate(W))
mass=sum(min(sum(v*t for v,t in zip(r,w))for w in W)for r in D.tolist())
cap=0;bound=0
for z in sorted(C.tolist(),reverse=True):
    if cap>=mass:break
    cap+=den*z;bound+=1
def save():
    a=np.zeros_like(loads);np.add.at(a,arr,D)
    assert np.array_equal(a,loads) and (np.sum(a>C[:,None],axis=1)<=1).all()
    emit(bound,len(set(arr)),'chance-constrained bin consolidation and integer weighted-mass certificate',y_unique_bin_per_item=arr)
save()

# Permute the active server set to the largest available capacities and
# remove one small server at a time. Every exchange preserves the 11-of-12
# service test at every other server. Intermediate pool items are never
# published. Searches include one-for-one and one-for-two displacement,
# slack-reducing swaps, tabu perturbations and capacity reorderings.
import itertools
deadline=float(os.environ['DEADLINE'])-22
amount=np.min((D.astype(float)/1.e9)@(np.array(W,float)/den).T,axis=1)
order=np.argsort(-C,kind='stable');x=np.asarray(arr,np.int32)
def demand(y):
    return np.partition(y,10,axis=1)[:,10]
def consolidate(assign,dest,deadline):
    label=assign.copy()
    groups=[set()for j in range(m)]
    for i,j in enumerate(label):groups[j].add(i)
    L=np.zeros((m,12),np.int64);np.add.at(L,label,D)
    # Freely re-label the retained pattern groups by available capacity.
    active=np.flatnonzero(np.bincount(label,minlength=m)>0)
    cloud=set(groups[dest]);groups[dest].clear();L[dest]=0
    label[list(cloud)]=-1
    ids=active[active!=dest]
    capacity=np.zeros(m,np.int64);capacity[ids[np.argsort(-demand(L[ids]))]]=C[order[:len(ids)]]
    assert np.all(demand(L[ids])<=capacity[ids])
    fit=capacity[:,None]-L
    taboo=np.zeros(n,np.int32)
    age=0;best=float(amount[list(cloud)].sum());stall=0;rep=0
    a1=a2=g2=None
    while cloud and time.time()<deadline and stall<450:
        age+=1;stall+=1
        i=max(cloud,key=lambda j:amount[j]*rng.uniform(.9,1.1)) if rng.random()<.7 else rng.choice(tuple(cloud))
        candidates=np.flatnonzero((fit[ids]<D[i]).sum(axis=1)<=1)
        passed=False
        if len(candidates):
            # Use the tightest feasible residual so small fillers are
            # concentrated in the bins where complementarity is useful.
            z=ids[candidates]
            u=int(z[np.argmin(fit[z,:].sum(axis=1))]);out=[]
            passed=True
        else:
            pool=np.flatnonzero((label>=0)&(taboo<age)&(amount<amount[i]*(1.0+min(.5,stall/450.))))
            if len(pool):
                g=label[pool]
                ok=(fit[g]+D[pool]<D[i]).sum(axis=1)<=1
                good=pool[ok]
                if len(good):
                    j=int(good[np.argmin(amount[good])]) if rng.random()<.9 else int(rng.choice(good))
                    out=[j];u=int(label[j]);passed=True
            if (not passed or amount[out[0]]>=amount[i]*.999)and (len(cloud)<20 and stall%3==0):
                # Generate and periodically refresh within-bin pairs.
                if a1 is None or age-rep>=28:
                    pairs=[(j,k)for u0 in ids for j,k in itertools.combinations(groups[u0],2)]
                    if pairs:
                        a1,a2=np.array(pairs,np.int32).T;g2=amount[a1]+amount[a2]
                    rep=age
                if a1 is not None:
                    mask=(g2<amount[i]*(1.0+min(.08,stall/3500.)))&(g2>amount[i]*.55)&(label[a1]>=0)&(label[a1]==label[a2])&(taboo[a1]<age)&(taboo[a2]<age)
                    pp=np.flatnonzero(mask)
                    if len(pp):
                        a,b=a1[pp],a2[pp]
                        ok=(fit[label[a]]+D[a]+D[b]<D[i]).sum(axis=1)<=1
                        feasible=pp[ok]
                        if len(feasible):
                            chosen=int(feasible[g2[feasible].argmin()])
                            if not passed or g2[chosen]<amount[out[0]]*.996:
                                out=[int(a1[chosen]),int(a2[chosen])];u=int(label[out[0]]);passed=True
        if passed:
            cloud.remove(i);cloud.update(out)
            for j in out:
                groups[u].remove(j);label[j]=-1;fit[u]+=D[j]
            groups[u].add(i);label[i]=u;taboo[i]=age+26;fit[u]-=D[i]
            score=float(amount[list(cloud)].sum())
            if score<best*.999:best=score;stall=0
        if age%17==0 or not passed:
            req=demand(capacity[ids,None]-fit[ids]);R=ids[np.argsort(-req,kind='stable')]
            new=C[order[:len(ids)]]
            assert (new>=np.sort(req)[::-1]).all()
            fit[R]+=new[:,None]-capacity[R,None];capacity[R]=new
    if cloud:return None
    pick=np.argsort(-capacity[ids],kind='stable')
    conv=np.full(m,-1,np.int32);conv[ids[pick]]=order[:len(ids)]
    y=conv[label];assert min(y)>=0
    return y

trial=0
while time.time()<deadline:
    counts=np.bincount(x,minlength=m)
    active=np.flatnonzero(counts>0)
    if len(active)-bound<=.0099*len(active):break
    savings=np.bincount(x,weights=amount,minlength=m)
    key=savings[active]*(1+np.minimum(counts[active],25)*rng.uniform(-.003,.006))
    short=active[np.argsort(key)[:min(140,len(active))]]
    d=int(short[(trial%len(short)) if trial<len(short)else int(rng.random()**2*len(short))])
    result=consolidate(x,d,deadline)
    if result is None:
        trial+=1
        if trial>440:break
        continue
    x=result;trial=0
    loads[:]=0;arr=x.tolist();np.add.at(loads,x,D)
    save()
    print('consolidation',len(set(arr)),'dual',bound,flush=True)


