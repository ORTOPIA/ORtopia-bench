import json,math
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter
c=json.loads(Path('instance.json').read_bytes())
def write(name,a):Path(name).write_text(json.dumps(a,allow_nan=False))
def emit(lo,hi,method,**d):
    assert lo<=hi and math.isfinite(lo) and math.isfinite(hi)
    write('solution.json',dict(lower_bound=lo,upper_bound=hi,method=method,**d))

from check_static_input import read_instance
import hashlib
p=Path(c['source_file']);assert hashlib.sha256(p.read_bytes()).hexdigest()==c['source_sha256']
_,D,a=read_instance(p)
w=a['TIME_WINDOW_SECTION'];s=[v[0] for v in a['SERVICE_TIME_SECTION']];q=[v[0]for v in a['DEMAND_SECTION']]
pw=F(c['traction_kw']);usable=F(c['usable_kwh'])
rate=F(c['night_usd_per_kwh'])*F(c['buy_meter_kw'])/F(c['battery_exchange_kw'])*pw/3600
customers=c['customers']
seed=json.loads(Path('seed.json').read_bytes());routes=[x['customers']for x in seed['routes']]
assert len(routes)==c['K'] and c['V_s']==[]
seed_value=seed['moving_seconds']
def feasible(x):
    if sum(q[j]for j in x)>c['capacity'] or length(x)*pw>3600*usable:return False
    i=0;t=0
    for j in x+[0]:
        t=max(t+D[i][j],w[j][0])
        if t>w[j][1]:return False
        i=j;t+=s[j]
    return True
lower=None

import os,random,time
rng=random.Random(36333); until=min(float(os.environ['DEADLINE'])-8,time.time()+2800)
def length(x):return sum(D[i][j] for i,j in zip([0]+x,x+[0]))
def check(routes):
    assert sorted(i for x in routes for i in x)==sorted(customers)
    assert all(feasible(x)for x in routes)
    return sum(length(x)for x in routes)
def polish(x):
    for _ in range(7):
        best=length(x);new=x
        for i in range(len(x)-1):
            for j in range(i+2,len(x)+1):
                z=x[:i]+x[i:j][::-1]+x[j:]
                v=length(z)
                if v<best and feasible(z):new,best=z,v
        if new is x:break
        x=new
    return x
assert check(routes)==seed_value
routes=[polish(x)for x in routes]
best=check(routes);costs=[length(x)for x in routes]
def save():
    assert check(routes)==best
    write('solution.json',dict(lower_bound=lower,upper_bound=str(best*rate),method='full-route relocation/exchange with audited source travel times',routes=routes,raw_total=best))
save()
for step in range(25300000):
    if time.time()>=until:break
    i,j=rng.sample(range(len(routes)),2)
    a,b=routes[i],routes[j]
    if not a:continue
    ia=rng.randrange(len(a));ib=rng.randrange(len(b)+1)
    if step%4==0:
        # Exchange short contiguous chains; include both forward and reverse orientations.
        ka=min(len(a)-ia,rng.randint(1,10))
        kb=min(len(b)-ib,rng.randrange(9))
        da=a[ia:ia+ka];db=b[ib:ib+kb]
        if step%8:da=da[::-1]
        if step%12:db=db[::-1]
        x,y=a[:ia]+db+a[ia+ka:],b[:ib]+da+b[ib+kb:]
    elif step%3==0:
        x,y=a[:ia]+b[ib:],b[:ib]+a[ia:]
    elif step%3==1:
        x,y=a[:ia]+a[ia+1:],b[:ib]+[a[ia]]+b[ib:]
    else:
        if not b:continue
        ib=min(ib,len(b)-1)
        x,y=a[:ia]+[b[ib]]+a[ia+1:],b[:ib]+[a[ia]]+b[ib+1:]
    prior=costs[i]+costs[j]
    if length(x)+length(y)>=prior and step%17:continue
    if not feasible(x)or not feasible(y):continue
    x,y=polish(x),polish(y)
    if length(x)+length(y)<prior:
        routes[i],routes[j]=x,y
        costs[i],costs[j]=length(x),length(y)
        best=sum(costs);save()
