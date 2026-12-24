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

import gurobipy as gp
def improve_rates(tag):
    X=incumbent()['decisions']
    m=model(PID+'_incentives')
    R=m.addVars(n);L=m.addVars(n)
    V=[F(r['volume']) for r in rows]
    B=[F(r['reference_rebate'])for r in rows]
    target=sum(b*v for b,v in zip(B,V))*F(a['pooled_terms']['payout_factor'])
    k=a['forecast_cost']
    def moments(r):
        H,L=r['H'],r['L']
        h,l=(sum(t for d,t in z) for z in (H,L))
        return F(h,h+l),lambda q:tuple(sum((min(d,q)*t for d,t in z),F(0))/m for m,z in [(h,H),(l,L)])
    groups=defaultdict(list)
    price=gp.LinExpr()
    obj=gp.LinExpr()
    records=[]
    for i,(r,x) in enumerate(zip(rows,X)):
        p=r['p']
        lam,s=moments(r);f=float(lam)
        rate=float(B[i])*R[i]
        groups[r['sku']].append(i)
        if x[0]=='N':
            q=F(x[1]);H,H0=s(q)
            N=lam*H+(1-lam)*H0
            rent=m.addVar()
            m.addConstr(rent>=float(lam*(H-H0))*(p+rate)-float(k/(1-lam)))
            if not q:R[i].ub=0
            obj+=rent
            price+=float(N)*rate
            records.append((q,p,N,H0,lam))
        else:
            q,ql=F(x[1]),F(x[4])
            HH,LH=s(q)
            HL,LL=s(ql)
            if not ql:L[i].ub=0
            low=L[i]
            high=(rate-(1-f)*low)/f
            m.addConstr(high>=0)
            m.addConstr(float(HH-LH)*(p+high)-float(HL-LL)*(p+low)>=float(k/(lam*(1-lam)))+1e-7)
            obj+=float(lam*(HL-LL))*low
            price+=float(lam*HH)*high+float((1-lam)*LL)*low
            records.append((q,p,HH,LH,lam,ql,HL,LL))
    for i,j in E:
        gap=float(F(a['rebate_gap']))-1e-7
        m.addConstr(R[i]-R[j]<=gap);m.addConstr(R[j]-R[i]<=gap)
    for key,ids in groups.items():
        if len(ids)<2:continue
        w=[float(V[i]*B[i])for i in ids]
        expr=gp.LinExpr(w,[R[i] for i in ids])
        m.addConstr(expr>=(.8+1e-7)*sum(w));m.addConstr(expr<=(1.1-1e-7)*sum(w))
    m.addConstr(price<=float(target)-1e-4)
    m.setObjective(obj)
    m.optimize()
    log('rates',m.Status)
    if not m.SolCount:return
    # Recover exact contracts at the proposed rational rates.
    for den in [10**8,10**10]:
        out=[]
        for i,(z,x) in enumerate(zip(records,X)):
            q,p,H,Ld,lam=z[:5]
            rate=F(round(R[i].X*den),den)*B[i]
            if x[0]=='N':
                fee=min((p+rate)*H,(p+rate)*Ld+k/(1-lam))
                out.append(['N',str(q),str(rate),str(fee)])
            else:
                ql,HL,LL=z[5:]
                low=min(F(round(L[i].X*den),den),rate/(1-lam))
                high=(rate-(1-lam)*low)/lam
                fee=(p+high)*H-(p+low)*(HL-LL)-k/lam
                out.append(['F',str(q),str(high),str(fee),str(ql),str(low),str((p+low)*LL)])
        try:val=check.evaluate(a,rows,E,out)[2]
        except ValueError as e:
            log('rounding',e);continue
        log('rate objective',val,submit(dict(decisions=out),tag))
        break
    m.dispose()

def scenario(r,x):
    p,c=r['p'],F(r['c'])
    V=F(r['volume'])
    H,L=r['H'],r['L'];M=max(t for t,_ in H+L)
    nh,nl=[sum(w for t,w in z) for z in (H,L)]
    l=F(nh,nh+nl);k=a['forecast_cost']
    a0,Q,B,T=check.contract(r,x,k,0,True)
    ratio=Q/V
    H0,L0=[set(t for t,_ in z)|{0,M} for z in (H,L)]
    prices=[(a0,ratio,T,x)]
    cache={}
    def sales(z):
        if z not in cache:
            cache[z]=tuple(sum((min(d,z)*count for d,count in ar),F(0))/m for ar,m in [(H,nh),(L,nl)])
        return cache[z]
    def push(s,u,paid,m,vals):
        if any(t.denominator>10**18 for t in vals):return
        prices.append((s,u,paid,[m]+list(map(str,vals))))
    def add(u):
        q=V*u
        if q<=0 or q>M:return
        h,b=sales(q);sn=l*h+(1-l)*b
        fee=min((p+B)*sn,(p+B)*b+k/(1-l))
        push(fee-c*q-B*sn,u,B*sn,'N',[q,B,fee])
        # For each target expected order enumerate knots in either conditional distribution.
        # A positive low-type rebate trades manufacturer profit against expected outlay.
        cuts={max(F(0),(q-l*M)/(1-l))}
        cuts.update(F(i)for i in H0|L0 if i<q and l*M+(1-l)*i>=q)
        cuts.update((q-l*i)/(1-l)for i in H0|L0 if i>q and q>=l*i)
        for low in sorted(cuts):
            high=(q-(1-l)*low)/l
            if high> M or high<=low:continue
            hh,hl=sales(high)
            lh,ll=sales(low)
            DH,DL=hh-hl,lh-ll
            slack=(p+B/l)*DH-p*DL-k/(l*(1-l))
            if slack<0:continue
            upper=min(B/(1-l),slack/(DH*(1-l)/l+DL))
            for rl in [F(0)]+([F(math.floor(10**8*upper),10**8)] if low and upper>0 else []):
                rh=(B-(1-l)*rl)/l
                fee=(p+rh)*hh-(p+rl)*DL-k/l
                tl=(p+rl)*ll
                paid=l*rh*hh+(1-l)*rl*ll
                val=l*fee+(1-l)*tl-c*q-paid
                push(val,u,paid,'F',[high,rh,fee,low,rl,tl])
    us={ratio}
    for step in shifts:
        if step:us.add(ratio+F(step,100))
    for j in H0|L0:
        u=F(j)/V
        if abs(u-ratio)<F(1,4)and j:us.add(u)
    # Include empirical support vertices and exact breakpoints of N participation rent.
    D=sorted(H0|L0)
    def rent(q):
        h,b=sales(q)
        return l*(p+B)*(h-b)-k/(1-l)
    for t,w in zip(D,D[1:]):
        q1,q2=F(t),F(w)
        s1,s2=rent(q1),rent(q2)
        if s1*s2<0:
            root=q1-s1*(q2-q1)/(s2-s1)
            z=F(round(root*10**6),10**6)/V
            if abs(z-ratio)<=F(1,3):us.add(z)
    for q1 in H0:
        for q2 in L0:
            if q1<=q2:continue
            z=(l*q1+(1-l)*q2)/V
            if abs(z-ratio)<=F(1,5):us.add(z)
    for u in sorted(us):
        if u.denominator<=10**10:add(u)
    # Keep the incumbent plus distinct supporting offers, including low-payment concessions.
    ids={0}
    for slope in (0,.03,.15):
        scores=sorted(range(len(prices)),key=lambda j:float(prices[j][0])-slope*float(prices[j][2]),reverse=True)
        picked=set()
        for j in scores:
            v=prices[j][1]
            if v in picked:continue
            ids.add(j);picked.add(v)
            if len(picked)>= (3 if not slope else 2):break
    for sigma in (-6,-3,3,6):
        k=max(range(len(prices)),key=lambda t:float(prices[t][0])+sigma*float(prices[t][1]*V)-.03*float(prices[t][2]))
        ids.add(k)
    return [prices[j] for j in sorted(ids)]
def run():
    data=incumbent()['decisions']
    m=model('menu_choices')
    m.Params.Method=1
    m.Params.SoftMemLimit=.43
    m.Params.TimeLimit=max(5,min(180,remaining()-30))
    m.Params.MIPGap=1e-5
    m.Params.IntFeasTol=1e-9
    m.Params.MIPFocus=1
    m.Params.Cuts=1
    q=m.addVars(n)
    alt=[];select=[]
    term=gp.LinExpr();pay=gp.LinExpr()
    by=defaultdict(list)
    total=0
    for i,(r,x)in enumerate(zip(rows,data)):
        if remaining()<60:return
        offers=scenario(r,x)
        v=m.addVars(len(offers),vtype='B')
        for j,(score,t,payment,contract)in enumerate(offers):
            v[j].Start=int(j==0)
            term.add(v[j],float(score))
            pay.add(v[j],float(payment))
        m.addConstr(q[i]==gp.LinExpr([float(z[1])for z in offers],list(v.values())))
        m.addConstr(v.sum()==1)
        alt.append(offers);select.append(v)
        by[r['site']].append((i,F(r['volume'])))
        total+=F(r['volume'])*F(r['reference_rebate'])
    log('offers',sum(map(len,alt)),remaining())
    for i,j in E:
        m.addConstr(q[i]-q[j]<=.25);m.addConstr(q[j]-q[i]<=.25)
    for ids in by.values():
        if len(ids)<2:continue
        m.addRange(gp.quicksum(float(weight)*q[i] for i,weight in ids),float(F(3,5)*sum(z for i,z in ids)),float(F(43,50)*sum(z for i,z in ids)))
    m.addConstr(pay<=float(total*F(57,100))-1e-6)
    m.setObjective(term,gp.GRB.MAXIMIZE)
    m.optimize()
    log('mip',m.Status,m.SolCount)
    if m.SolCount:
        proposal=[opts[max(v,key=lambda k:v[k].X)][3]for opts,v in zip(alt,select)]
        log('score',m.ObjVal,submit(dict(decisions=proposal),'forecast-split-reoptimization'))
    m.dispose()

for shifts in [[-8,-4,-2,-1,1,2,4,8],[-5,-2,-1,1,2,5]]:
    if remaining()>180:
        run()
        improve_rates('rebate-tick-adjustment')

