from common import *
from fractions import Fraction as F
from collections import defaultdict,Counter
sys.path.insert(0,str(CASE))
import check
a,_=check.load()
rows=a['rows'];E=a['edges'];n=len(rows)
def model(name):
    import gurobipy as gp
    env=gp.Env(empty=True)
    env.setParam('OutputFlag',0)
    env.start()
    m=gp.Model(name,env=env)
    m.Params.Threads=1
    m.Params.SoftMemLimit=.39
    m.Params.TimeLimit=max(1,min(300,remaining()-30))
    m.Params.Method=1
    m.Params.FeasibilityTol=1e-8
    m.Params.OptimalityTol=1e-8
    return m
def log(*a):
    print(*a,flush=True)

def intervals(r):
    c=F(r['c'])
    opts=check.response(r,a['prior'][str(r['sku'])],a['prior_weight'],c,True)
    B=[p*y/c-q for y,p,q in opts]
    for y,p,q in opts:
        lo,hi=F(0),F(1)
        for j,b in enumerate(B):
            if j<q:lo=max(lo,(b-B[q])/(q-j))
            elif j>q:hi=min(hi,(B[q]-b)/(j-q))
            if hi<lo:break
        if lo<=hi:yield q,y,lo,hi
def priority(r):
    w=F(r['c'])*r['median_refill']
    if r['priority']=='high':return (r['sku'],'high'),w,F(a['pooled_terms']['high_cap'])
    if r['priority']=='low':return (r['sku'],'low'),-w,F(a['pooled_terms']['low_floor'])
    return None,F(0),F(0)
def budget():
    return sum(F(r['c'])*r['median_refill']*F(a['budget_fraction']) for r in rows)

import gurobipy as gp
R=[list(intervals(r))for r in rows]
import random
def optimize(radius,limit,tag):
    rng=random.Random(88071+seed)
    neighbors=[[]for r in rows]
    for i,j in E:neighbors[i].append(j);neighbors[j].append(i)
    chosen=set()
    # Consecutive graph neighborhoods, using dense local routes over many SKUs.
    while len(chosen)<3800:
        here=rng.randrange(n)
        pool={here}
        for k in range(rng.randint(2,4)):
            pool.update({j for i in tuple(pool) for j in neighbors[i]})
        chosen.update(pool)
    m=model(PID+'_interval_MIP')
    m.Params.Method=-1
    m.Params.MIPGap=0.00002
    m.Params.Presolve=2
    m.Params.Cuts=1
    m.Params.SoftMemLimit=.44
    m.Params.MIPFocus=1
    m.Params.Heuristics=.22
    m.Params.TimeLimit=max(1,min(limit,remaining()-40))
    m.Params.IntFeasTol=1e-9
    x=m.addVars(n,lb=0,ub=1)
    current=list(map(F,incumbent()['decisions']))
    groups=defaultdict(list)
    pay=gp.LinExpr();score=gp.LinExpr();count=0
    for i,(row,rs)in enumerate(zip(rows,R)):
        c=F(row['c'])
        v=float(current[i])
        base={'low':.36,'high':.24,'ordinary':.30}[row['priority']]
        start=.99998*v+.00002*base
        rr=radius if i in chosen else .00002
        l=max(0.,v-rr);h=min(1.,v+rr)
        x[i].Start=start
        T=[]
        for q,y,u,w in rs:
            lm=max(l,float(u)+(1e-7 if u else 0))
            hm=min(h,float(w)-(1e-7 if w!=1 else 0))
            if hm>=lm:T.append((q,float(y),lm,hm))
        if len(T)==1:
            q,y,lm,hm=T[0]
            x[i].LB=lm;x[i].UB=hm
            pay+=float(c*q)*x[i]
            score+=y
        else:
            # One active response interval. A fractional relaxation is its perspective hull.
            switch=[];rates=[]
            for q,y,lm,hm in T:
                z=m.addVar(vtype='B')
                e=m.addVar(lb=0)
                z.Start=int(lm<=start<=hm)
                e.Start=start if lm<=start<=hm else 0
                m.addConstr(e>=lm*z)
                m.addConstr(e<=hm*z)
                pay+=float(c*q)*e
                score+=y*z
                switch.append(z);rates.append(e);count+=1
            m.addConstr(gp.quicksum(switch)==1)
            m.addConstr(gp.quicksum(rates)==x[i])
        key,w,b=priority(row)
        if key:groups[key].append((i,w,b))
    cap=budget()
    m.addConstr(pay<=float(cap)-1e-3)
    for key,items in groups.items():
        if len(items)<2:continue
        m.addConstr(gp.quicksum(float(w)*x[i]for i,w,b in items)<=float(sum(w*b for i,w,b in items))-1e-5)
    g=float(F(a['max_gap']))-1e-7
    for i,j in E:
        m.addConstr(x[i]-x[j]<=g)
        m.addConstr(x[j]-x[i]<=g)
    m.setObjective(score,gp.GRB.MAXIMIZE)
    log('interval neighborhood',radius,count)
    m.optimize()
    log('solver',m.Status,m.SolCount,remaining())
    if m.SolCount:
        log('objective',m.ObjVal)
        proposal=[format(min(1.,max(0.,x[i].X)),'.11f')for i in range(n)]
        log('verified',submit(dict(decisions=proposal),tag))
    m.dispose()

for seed in range(25,35):
    if remaining()<65:break
    optimize(.27,48,'subsidy-market-block-'+str(seed))
