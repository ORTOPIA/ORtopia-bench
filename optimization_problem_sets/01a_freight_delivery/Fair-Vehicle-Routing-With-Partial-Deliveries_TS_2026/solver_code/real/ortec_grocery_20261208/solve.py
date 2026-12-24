import json,math
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter
c=json.loads(Path('instance.json').read_bytes())
def write(name,a):Path(name).write_text(json.dumps(a,allow_nan=False))
def emit(lo,hi,method,**d):
    assert lo<=hi and math.isfinite(lo) and math.isfinite(hi)
    write('solution.json',dict(lower_bound=lo,upper_bound=hi,method=method,**d))

from build_input import parse,Counter
from certificate import independent_fill,verify_dual
import numpy as np
D,xy,de,Q=parse();freq=sorted(Counter(de[1:]).items())
assert Q==c['capacity'] and c['target_fill_rate']=='9/10' and freq==list(map(tuple,c['common_positive_demand_frequency']))
K,fill,scale=independent_fill(Q,freq,len(de)-1)
assert K==11
customers=list(range(1,len(de)));assert [u+1 for u in customers]==c['customer_ids']
seed=json.loads(Path('polished.json').read_bytes());routes=seed['routes'];seed_value=seed['total_seconds']
rate=1
def feasible(x):return 1<=len(x)<=K
lower=verify_dual(json.loads(Path('cut-bound.json').read_bytes()),np.array(D,np.int64),K)

# Two-tour cut and recombine. No local DP value is used as a global bound.
import os,random,time
rng=random.Random(2723)
until=float(os.environ['DEADLINE'])-32
timed='w'in globals()
def length(x):
    return sum(D[i][j] for i,j in zip([0]+x,x+[0]))
def check(rs):
    assert sorted(i for x in rs for i in x)==sorted(customers)
    assert all(feasible(x) for x in rs)
    return sum(length(x) for x in rs)
assert check(routes)==seed_value
z=json.loads(Path('solution.json').read_bytes())
t0=z['routes'];best=check(t0);assert F(z['upper_bound'])==best*rate
if best<seed_value:routes=t0
else:best=seed_value
count=len(routes);costs=[length(z) for z in routes]
print('archive',best,float(best*rate),count,flush=True)
def save():
    assert check(routes)==best
    write('stage.tmp',dict(lower_bound=lower,upper_bound=str(best*rate),method='two-tour directed chain regrouping and resource constrained subset dynamic programming',routes=routes,raw_total=best))
    Path('stage.tmp').replace('solution.json')
save()
def cluster(a,b,m):
    # Cut at long links, near the other tour and at random positions.
    edges=[]
    for k,(r,o) in enumerate(((a,b),(b,a))):
        for h,(x,y) in enumerate(zip(r,r[1:]),1):
            score=(D[x][y]+5)**.68
            if o and rng.random()<.64:score/=max(5,min(min(D[x][j],D[j][y]) for j in o))**.61
            edges.append((rng.expovariate(score),k,h))
    cuts=sorted(edges)[:max(0,m-int(bool(a))-int(bool(b)))]
    blocks=[]
    for k,r in enumerate((a,b)):
        pos=[0]+sorted(h for _,j,h in cuts if j==k)+[len(r)]
        blocks.extend(r[x:y] for x,y in zip(pos,pos[1:]) if y>x)
    return blocks
def refine(a,b,m):
    blocks=cluster(a,b,m);N=1<<len(blocks)
    freq=[sum(q[j]for j in v) if timed else len(v)for v in blocks]
    cap=c['capacity'] if timed else K
    total=sum(freq)
    cargo=[0]*N
    DP=[{} for _ in range(N)]
    terminal={0:(0,())}if timed else {}
    DP[0][0]=[(0,0,())]
    # Each block has a fixed order. Store distance and earliest completion time.
    for mask in range(N):
        if not DP[mask]:continue
        if mask%128==0 and time.time()>=until:return
        rem=N-1-mask
        while rem:
            bit=rem&-rem;rem-=bit;i=bit.bit_length()-1
            h=mask+bit;load=cargo[mask]+freq[i]
            if load>cap:continue
            cargo[h]=load
            v=blocks[i]
            local=sum(D[p][j]for p,j in zip(v,v[1:]))
            last=v[-1];front=DP[h].setdefault(last,[])
            for prev,labels in DP[mask].items():
                add=D[prev][v[0]]+local
                for cost,ts,route in labels:
                    dist=cost+add;tm=0
                    if timed:
                        u=prev;tm=ts
                        for dest in v:
                            tm=max(tm+D[u][dest],w[dest][0])
                            if tm>w[dest][1]:break
                            tm+=s[dest];u=dest
                        else:u=-1
                        if u!=-1:continue
                    if any(x<=dist and y<=tm for x,y,_ in front):continue
                    path=route+tuple(v)
                    front[:]=[(x,y,p) for x,y,p in front if x<dist or y<tm]
                    front.append((dist,tm,path))
                    final=dist+D[last][0]
                    if total-load<=cap and (h not in terminal or final<terminal[h][0]) and feasible(list(path)):
                        terminal[h]=(final,path)
    base=length(a)+length(b);choice=None
    for mask,(v,first) in terminal.items():
        other=terminal.get(N-1-mask)
        if other and v+other[0]<base:
            base=v+other[0];choice=list(first),list(other[1])
    return choice
def nearby(i):
    if not routes[i]:return rng.choice([j for j,z in enumerate(routes)if z and j!=i])
    while True:
        j=rng.randrange(count)
        if i!=j:break
    if rng.random()<.18:return j
    u=rng.choice(routes[i]);near=sorted((min(min(D[u][v],D[v][u])for v in z),h)for h,z in enumerate(routes)if h!=i and z)
    return near[int((rng.random()**2)*min(9,len(near)))][1]
step=0
while time.time()<until:
    i=rng.randrange(count);j=nearby(i);step+=1
    z=refine(routes[i],routes[j],rng.choice([8,9,10,11] if not timed else [8,9,10]))
    if z is None:continue
    routes[i],routes[j]=z
    costs[i],costs[j]=map(length,z)
    assert sum(costs)<best
    best=sum(costs);save()
    print('improved',step,best,float(best*rate),flush=True)
print('done',best,step,flush=True)

