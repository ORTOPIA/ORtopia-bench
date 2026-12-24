import json,math
from pathlib import Path
from fractions import Fraction as F
from time import perf_counter
c=json.loads(Path('instance.json').read_bytes())
def write(name,a):Path(name).write_text(json.dumps(a,allow_nan=False))
def emit(lo,hi,method,**d):
    assert lo<=hi and math.isfinite(lo) and math.isfinite(hi)
    write('solution.json',dict(lower_bound=lo,upper_bound=hi,method=method,**d))

import os,time,random,bisect
rng=random.Random(8);due=min(time.time()+270,float(os.environ['DEADLINE'])-8)
p=c;T=len(p['days']);n=p['lab_index'];D=p['distance_km']
plan=json.loads(Path('seed.json').read_bytes())['routes']
rules=[p['day_type'][u]for _,u in p['days']]
def mileage(r):return sum(D[i][j] for i,j in zip([0]+r,r+[0]))
def costday(r):return sum(map(mileage,r))
km=sum(map(costday,plan));first=sum(map(costday,plan[:7]))
vis=[[]for _ in range(n)]
for t,r in enumerate(plan):
    assert [n] in r and len(r)<=rules[t]['c']
    for i in [0]+[i for tr in r for i in tr if i!=n]:vis[i].append(t)
cum=[[0]for _ in range(n)]
for day in rules:
    for row,u in zip(cum,day['u']):row.append(row[-1]+u)
# A pickup on day a from site i returns on its first visit day >= a+6.
# Site contribution per inter-pickup interval then follows prefix sums.
def score(i,days):
    q=cum[i];b=0;v=0
    for a in days:
        end=bisect.bisect_left(days,a+6)
        v+=(q[a]-q[b])*(days[end] if end<len(days)else T+7);b=a
    return v+(q[-1]-q[b])*(T+7)
def delta(i,t,adding):
    d=vis[i]
    m=bisect.bisect_left(d,t)
    # only pickups dated >= t-6 can redirect their next visit, except
    # the immediate predecessor of that interval. Keep the full prefix.
    if adding:d.insert(m,t)
    else:assert d.pop(m)==t
    new=score(i,d)
    if adding:d.pop(m)
    else:d.insert(m,t)
    return new-current[i]
current=[score(i,v)for i,v in enumerate(vis)]
for it in range(4500):
    if time.time()>due:break
    t=rng.randrange(T);day=rules[t];r=plan[t]
    available=list(set(range(1,n))-set(i for tr in r for i in tr))
    if not available or len(r)<2:continue
    node=rng.choice(available)
    a=rng.randrange(1,len(r));seq=r[a]
    if n in seq:continue
    j=rng.randrange(len(seq));old=seq[j]
    y=seq[:j]+seq[j+1:]
    z=min((y[:k]+[node]+y[k:]for k in range(len(y)+1)),key=mileage)
    if mileage(z)>day['R_km']:continue
    diff=mileage(z)-mileage(seq)
    if km+diff>p['budget_km']or(t<7 and first+diff>p['first_week_budget_km']):continue
    gv=delta(node,t,True);lv=delta(old,t,False)
    if gv+lv>0 or (gv+lv==0 and diff>=0):continue
    current[node]+=gv;current[old]+=lv;vis[old].remove(t);bisect.insort(vis[node],t)
    km+=diff
    if t<7:first+=diff
    r[a]=z
assert km<=p['budget_km'] and first<=p['first_week_budget_km']
state=[[0]*7 for _ in range(n)];pending=[[0]*3 for _ in range(n)];total=lower=0
for t,(day,r) in enumerate(zip(rules,plan)):
    active={0,n};R=day['R_km'];H=day['H'];g=D[0][:]
    for x in r:
        assert len(x)<=H and mileage(x)<=R
        last=0;length=0
        for j in x:
            if j!=n:assert j not in active
            active.add(j);length+=D[last][j];g[j]=length;last=j
    assert all(D[j][0]<=g[j]<=R-D[0][j]for j in range(1,n+1))
    assert all(g[j]-g[i]>=D[i][j]-R for i in range(1,n+1)for j in range(1,n+1))
    for i in range(n):
        s=state[i];v=pending[i];arr=day['u'][i]
        f=[arr,s[0] if i in active else 0,v[0],s[2],v[1],s[4],v[2],s[6]if i in active else 0]
        pending[i]=[f[1],f[3],f[5]];state[i]=[s[k]+f[k]-f[k+1]for k in range(7)]
        assert min(state[i])>=0 and max(state[i])<=p['M']
        total+=sum(state[i]);lower+=arr*(min(7,T-t)+(7 if T-t<=7 else 0))
total+=7*sum(map(sum,state))
emit(lower/T,total/T,'five-year route visit exchanges, full inventory replay and all-visit relaxation',routes=plan,mileage=km,numerator=total)

# Cost beyond earliest possible return. At arrival t a return no later
# than t+7+h requires a nondecreasing sequence of delays d[0..3] in
# [0,h] at site, lab, lab, site offsets (1,3,5,7). Every nondecreasing
# sequence l[0..h] in 0..3 gives a valid completion cut: j -> l[d[j]]
# has a fixed point. Hence at least one indicated visit must occur.
# No mandatory lab visits are assumed: the lab consumes one entire
# courier if used, because arcs between facilities and lab are forbidden.
import itertools,numpy as np,scipy.sparse as sp,gurobipy as gp
from array import array
def incompat(rule):
    H=rule['H'];R=rule['R_km']
    dist=np.array(D,dtype='i8')
    assert np.array_equal(dist,dist.T)and dist.min()>=0
    for j in range(len(D)):dist=np.minimum(dist,dist[:,j,None]+dist[None,j,:])
    bad={i:{j for j in range(1,n)if j!=i and dist[0,i]+dist[i,j]+dist[j,0]>R}for i in range(1,n)}
    # A route visiting i cannot serve any incompatible partner.
    penalties={i:max(0,H-(n-1-len(bad[i])))for i in bad}
    rows=[]
    def visit(P,X,chosen):
        if not P and not X:
            if len(chosen)>1:rows.append(({j:1 for j in chosen},1))
            if any(penalties[j]for j in chosen):
                rows.append(({j:(1+penalties[j] if j in chosen else 1)for j in bad},H))
            return
        for i in sorted(P):
            visit(P&bad[i],X&bad[i],chosen|{i})
            P.remove(i);X.add(i)
    visit(set(bad),set(),set())
    return [({i:1 for i in bad},H)]+rows
def bound(left):
    # site-day columns 1..n consist of n-1 nonhub facilities and the lab.
    rc={name:incompat(p['day_type'][name])for name in p['day_type']}
    assert p['processing_lags_days']=={'3':1,'5':1,'7':1} and rules[0]['u'][0]==0
    I=array('i',[0]);J=array('i');V=array('i');rhs=array('i')
    cost=array('i',[0])*(n*T)
    for t,(_,kind)in enumerate(p['days']):
        for coeff,k in rc[kind]:
            for j,a in coeff.items():J.append(t*n+j-1);V.append(a)
            J.append(t*n+n-1);V.append(k)
            I.append(len(J));rhs.append(k*rules[t]['c'])
    for t,rule in enumerate(rules):
        for j,u in enumerate(rule['u']):
            if not j or not u:continue
            for h in range(min(3,T-t-7)):
                col=len(cost);cost.append(u*(8 if t+h+7==T-1 else 1))
                for cut in itertools.combinations_with_replacement(range(4),h+1):
                    J.append(col);V.append(1)
                    for a,b in enumerate(cut):
                        index=n if b in (1,2) else j
                        J.append((t+1+2*b+a)*n+index-1);V.append(-1)
                    I.append(len(J));rhs.append(0)
    A=sp.csr_matrix((np.asarray(V),np.asarray(J),np.asarray(I)),shape=(len(rhs),len(cost)),dtype=np.int32)
    b=np.asarray(rhs,dtype=np.int64);g=np.asarray(cost,dtype=np.int64)
    print('temporal LP',A.shape,A.nnz,flush=True)
    M=gp.Model('temporal')
    M.Params.Threads=1;M.Params.Method=1;M.Params.DisplayInterval=30
    M.Params.TimeLimit=max(1.,float(os.environ['DEADLINE'])-time.time()-20.)
    y=M.addMVar(len(g),ub=1.,obj=g)
    rows=M.addMConstr(A,y,'<',b)
    M.ModelSense=gp.GRB.MAXIMIZE;M.optimize()
    if M.Status!=gp.GRB.OPTIMAL:return left
    # Exact integral recomputation of the LP dual, including all bound
    # corrections; any nonnegative choice is a valid upper certificate.
    den=100000
    r=np.rint(np.maximum(rows.Pi,0)*den)
    assert r.max()<10**9
    r=r.astype(np.int64)
    val=int(r@b)+int(np.maximum(0,g*den-A.T@r).sum())
    loss=int(g.sum())-val//den
    np.savez_compressed('temporal-dual.npz',dual=r,denominator=den)
    return left+loss
try:
    proof=bound(lower)
    print('certificate',proof,total,flush=True)
    assert proof<=total
    emit(proof/T,total/T,'Calendar-specific visit packing, ordered pickup/laboratory/return delay cuts, integer LP dual and exact inventory replay',routes=plan,mileage=km,numerator=total,lower_bound_numerator=proof)
except Exception:
    import traceback;traceback.print_exc()


