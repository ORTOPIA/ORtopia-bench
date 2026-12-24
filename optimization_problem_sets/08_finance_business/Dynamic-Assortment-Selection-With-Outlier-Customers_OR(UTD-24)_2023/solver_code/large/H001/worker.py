"""One-sided screening and policy search for P0469-large."""
import copy
import itertools
import json
import math
import time
from decimal import Decimal as Dec, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations

import clarabel
import numpy as np
import scipy.sparse as sp
from scipy.optimize import brentq, linprog
from numba import njit

TICK = 10**10
UNIT = 10**8
now = time.monotonic


def solve(instance, prior_policy, initial_upper, seconds):
    """Supply the evaluation instance, an initial policy and its upper bound."""
    def load():
        return instance
    def reference():
        return copy.deepcopy(prior_policy)

    def data():
     d=load()
     acts=[m for k in range(4)for m in itertools.combinations(range(9),k)]
     probs=[];gaps=[]
     for row in d['utility_thousandths_private']:
        q=[];gain=[]
        for m in acts:
            den=1000+sum(row[i]for i in m)
            q.append([F(1000,den)]+[F(row[i],den)for i in m]+[F(0)]*(3-len(m)))
            gain.append(F(sum(d['revenue_thousandths'][i]*row[i]for i in m),1000*den))
        probs.append(q)
        gaps.append([max(gain)-v for v in gain])
     return probs,gaps

    def exp_up(x):
     with localcontext() as ctx:
      ctx.prec=65
      arg=(Dec(x.numerator)/Dec(x.denominator)).next_plus()
      return F(arg.exp().next_plus())

    def values(d):
     vs=d['utility_thousandths_private'];r=d['revenue_thousandths']
     assert len(vs)==6 and len(r)==9 and d['capacity']==3 and d['contamination_budget']==193
     def revenue(i,m):
      v=vs[i];return F(sum(r[k]*v[k]for k in m),1000*(1000+sum(v[k]for k in m)))
     acts=[m for k in range(4)for m in combinations(range(9),k)]
     opts=[max(acts,key=lambda m:revenue(i,m))for i in range(6)]
     def data(i,m):
      assert m in acts and len(m)==3
      return (1000,)+tuple(vs[i][k]for k in m),revenue(i,opts[i])-revenue(i,m)
     return opts,data

    def point(seq,x):
     v=[F(0)]*6;v[seq[0]]=x
     for k in seq[1:]:v[k]=(1-x)/(len(seq)-1)
     return tuple(v)

    @njit(cache=False)
    def rate(p,g,z,x,iterations,tol):
     ll=np.empty((6,4));r=np.zeros(4)
     for i in range(6):
      if not z[i]:continue
      for y in range(4):
       r[y]+=p[i,y]*z[i]
       ll[i,y]=math.log(p[i,y])
     scores=np.zeros((6,4));ans=np.zeros_like(scores);best=-100.
     t=np.empty(4);b=np.empty(4);w=np.empty(4);rn=np.empty(4)
     for it in range(iterations):
      for y in range(4):w[y]=math.log(r[y]);rn[y]=0.
      for i in range(6):
       if not z[i]: continue
       for y in range(4):t[y]=ll[i,y]-w[y]
       h=x[6+i]
       for k in range(5):
        den=0.;num=x[6+i]
        for y in range(4):
         if k==0 or h+t[y]>0.:
          den+=p[i,y];num-=p[i,y]*t[y]
        h1=num/den
        if abs(h-h1)<1.e-14:break
        h=h1
       c=math.exp(h);mass=0.
       for y in range(4):
        b[y]=max(r[y],c*p[i,y]);mass+=b[y]
       for y in range(4):
        scores[i,y]=b[y]/mass
        rn[y]+=z[i]*scores[i,y]
      val=0.
      for i in range(6):
       if not z[i]: continue
       l=0.;m=100.
       for y in range(4):
        v=math.log(scores[i,y]/rn[y]);l+=p[i,y]*v;m=min(m,v)
        scores[i,y]=v
       val+=z[i]*(min(l,m+x[6+i])-x[i]*g[i])
      if val>best:
       best=val
       for i in range(6):
        for y in range(4):ans[i,y]=scores[i,y]
      err=0.
      for y in range(4):err=max(err,abs(rn[y]-r[y]));r[y]=rn[y]
      if err<tol:break
     return best,ans

    @njit(cache=False)
    def value(p,g,zs,x,it):
     out=np.empty((len(zs),len(g)))
     for j,z in enumerate(zs):
      for a in range(len(g)):out[j,a]=rate(p[a],g[a],z,x,it,1e-8)[0]
     return out

    def root(x,tax):
     return brentq(lambda u:np.logaddexp.reduce(193*x[6:]+(tax-u)*x[:6]),1,3000)

    def poly(order,q):return [point(order[:k],r)for k in range(2,len(order)+1)for r in (q,F(1,k))]

    def document(rules,x,u,q,rows,active,faces,cache):
     # choose scores giving the larger weighted lower value at each menu-prior pair
     keys=list(dict.fromkeys((m,z)for _,z,w in rows for m,f in w));cards=[]
     for m,z in keys:
        ids=[i for i in range(6)if z[i]]
        h,A=rate(P[m],G[m],np.array(z,float),x,500,1.e-12)
        B=A[ids]
        if (m,z)in cache:
            C=cache[m,z].copy();p=P[m,ids];v=np.array([z[i]for i in ids],float)
            C-=np.maximum(0.,np.log(v@np.exp(C)))[None,:]
            f=lambda a:v@np.minimum((a*p).sum(1),a.min(1)+x[6:][ids])
            if f(C)>f(B):B=C
        cards.append([int(m),[str(t)for t in z],np.floor((B-1.e-9)*TICK).astype(np.int64).tolist()])
     return dict(q=str(q),t=[str(t)for t in x[:6]],D=[str(t)for t in x[6:]],
                 U=str(math.ceil((u+1.e-5)*1.e6)/1.e6),rules=rules,
                 screens=active,no_three=faces,scores=cards)

    def amount(rule):
        return rule['charge']*(TICK+max(rule['step']))/(TICK*TICK)

    def rowset(rules,q):
        tax=np.zeros(6);g=G.copy()
        A={}
        for r in rules:
            i=r['i'];tax[i]=amount(r);g[[r['opt'],r['alt']],i]-=np.array(r['step'])*(r['charge']/TICK**2)
            A[i]=r
        rows=[]
        for i in range(6):
            m=int(opts[i]);w=((m,TICK),)
            jtargets=[j for j in range(6)if j!=i]
            if i in A:
                r=A[i]
                wm=tuple(sorted([(m,TICK-r['w']),(r['alt'],r['w'])]))
                rows.extend((i+2,point((i,j),q),wm)for j in jtargets)
                for rec in r['tests']:jtargets.remove(rec['j'])
            rows.extend((0,point((i,j),q),w)for j in jtargets)
        return tax,g,rows

    def ledger(rules,menus,opts,data):
        assert len(rules)==len({r['i']for r in rules})<=6
        tax=[F(0)]*6;rebates={};failure=[5*exp_up(F(-26))for _ in range(6)]
        for r in rules:
            i,a,m,w,c,H=[r[k]for k in ('i','alt','opt','w','charge','confidence')]
            h=r['step'];assert len(h)==2 and all(type(x)==int and 0<x<TICK for x in h)
            assert all(type(x)==int for x in (i,a,m,w,c,H)) and 0<=i<6 and c>0 and 10<=H<=50
            assert 0<w<TICK and 0<=a<len(menus)and a!=m and 0<=m<len(menus)
            assert menus[m]==opts[i]
            acts=[m,a]+r.get('extra',[]);steps=h+r.get('step_extra',[])
            assert len(acts)==len(set(acts))==len(steps)
            assert all(type(k)==int and 0<=k<len(menus) for k in acts)
            assert all(type(x)==int and 0<x<TICK for x in steps)
            for k,z in zip(acts,steps):rebates[i,k]=F(c*z,TICK*TICK)
            assert (TICK-w)*rebates[i,m]+w*rebates[i,a]>=w*data(i,menus[a])[1]
            n=len(r['tests'])
            assert 0<n==len({t['j']for t in r['tests']})<=5
            log=F(r['log'])
            assert log>=0 and (log==0 if n==1 else n*exp_up(-log)<=1)
            ratios=[];scales=[]
            for test in r['tests']:
                j=test['j'];assert type(j)==int and 0<=j<6 and i!=j
                theta=F(test['theta'])
                assert 0<=theta<=2 and (n==1 or theta>0)
                assert len(test['rows'])==len(acts)
                A=[];B=[];gaps=[]
                for k,row in zip(acts,test['rows']):
                    s=row['score'];u=row['alpha'];v=row['beta']
                    assert len(s)==4 and all(type(x)==int for x in s+[u,v])
                    assert min(s)==0 and 0<=v<u<=max(s)
                    p=data(i,menus[k])[0];q=data(j,menus[k])[0]
                    if theta:
                        assert sum(x*exp_up(theta*F(u-y,UNIT))for x,y in zip(p,s))<=sum(p)
                    else:assert u*sum(p)<=sum(x*y for x,y in zip(p,s))
                    assert sum(x*exp_up(F(y-v,UNIT))for x,y in zip(q,s))<=sum(q)
                    A.append(u);B.append(max(s)-v);gaps.append(u-v)
                barrier=H*UNIT+193*max(B)
                assert barrier==test['threshold']
                failure[j]+=exp_up(F(-H))
                limit=barrier+max(B)+193*max(A)
                ratios.extend(F(limit*z,TICK*gap)for z,gap in zip(steps,gaps))
                scales.append(theta*F(limit,UNIT))
            factor=max(ratios)*(1+log/min(scales)if n>1 else 1)
            assert factor<=F(r['factor'])
            tax[i]=F(r['factor'])*F(c,TICK)
        penalty=[]
        for i in range(6):
            # All online offers have exactly three items.
            high=max(data(i,m)[1]for m in menus)
            assert 0<=high<=1
            penalty.append(F(math.ceil(1000063*failure[i]*high*10**8),10**8))
        return tax,rebates,penalty

    def allowances(rules):
        opts,data=values(load())
        return ledger(rules,list(combinations(range(9),3)),opts,data)

    def combined_tax(rules):
        a,b,p=allowances(rules)
        return [x+y for x,y in zip(a,p)]

    def upper_for(T,D,tax):
        T=list(map(F,T));D=list(map(F,D))
        def fits(k):
            return sum(exp_up(193*d+t*(c-F(k,10**7)))for t,d,c in zip(T,D,tax))<=1
        a=0;b=300*10**7
        assert fits(b)
        while b>a+1:
            m=(a+b)//2
            if fits(m):b=m
            else:a=m
        return f'{b//10**7}.{b%10**7:07d}'

    @lru_cache(None)
    def channel(i,k):
        v=np.asarray(data_private(i,menus[k])[0],float);return v/v.sum()

    def build(i,j,acts,score,theta,H):
        A=[];B=[];gaps=[];rows=[]
        for k,s in zip(acts,score):
            p=channel(i,k);q=channel(j,k);s=np.array(s,dtype=np.int64)
            if theta:a=math.floor(-UNIT*np.log(p@np.exp(-theta*s/UNIT))/theta)-3
            else:a=math.floor(p@s)-2
            b=math.ceil(UNIT*np.log(q@np.exp(s/UNIT)))+3
            if not 0<=b<a<=s.max():return None
            A.append(a);B.append(int(s.max())-b);gaps.append(a-b)
            rows.append(dict(score=s.tolist(),alpha=a,beta=b))
        th=H*UNIT+193*max(B);L=th+max(B)+193*max(A)
        return dict(j=j,rows=rows,theta=str(theta),threshold=th),L,gaps

    def logcap(n):return F(math.ceil(math.log(n)*1.e8)+1,10**8)if n>1 else F(0)

    def upgrade(r,H=17,fast=False):
        i=r['i'];n=len(r['tests']);best=math.inf;result=None
        acts=(r['opt'],r['alt']);steps=r['step']
        ths=[0.]if n==1 else ([.12,.20,.35]if fast else [.045,.06,.09,.12,.16,.21,.29,.4,.55])
        for th in ths:
            tests=[];ratios=[];scales=[]
            for t in r['tests']:
                j=t['j'];source=np.asarray([u['score']for u in t['rows']])
                selected=None;v=math.inf
                for scale in ([1.]if fast else [.42,.55,.7,.82,.94,1.,1.08,1.22,1.4,1.7]):
                    a=build(i,j,acts,np.rint(source*scale).astype(np.int64),th,H)
                    if a is None:continue
                    test,L,gaps=a
                    ratio=max(F(L*h,TICK*g)for g,h in zip(gaps,steps))
                    q=float(ratio)*(1+math.log(n)*UNIT/(L*th)if n>1 else 1)
                    if q<v:
                        selected=test,ratio,F(str(th))*F(L,UNIT)
                        v=q
                if selected is None:break
                test,ratio,magnitude=selected
                tests.append(test);ratios.append(ratio);scales.append(magnitude)
            if len(tests)!=n:continue
            scale=max(ratios)*(1+logcap(n)/min(scales)if n>1 else 1)
            if scale<best:
                best=scale;result=dict(**{k:r[k]for k in ('i','alt','opt','step','w','charge')},tests=tests,
                    confidence=H,log=str(logcap(n)),factor=str(scale))
        assert result is not None
        return result

    def convert(H=17):
        b=reference()
        b['rules']=[upgrade(r,H)for r in b['rules']]
        tax=combined_tax(b['rules']);b['tax']=[str(y)for y in tax]
        b['U']=upper_for(b['t'],b['D'],tax)
        b['bridges']=[]
        return b

    def choose_more(i,j,k,theta,capA,capB):
        p=channel(i,k);q=channel(j,k)
        if np.all(np.abs(p-q)<1.e-15):return None
        amp=np.geomspace(.0003,2.2,84)
        # Binary and clipped monotone likelihood scores.
        center=(np.log(p)-np.log(q))/(1+theta)
        a=amp[:,None];cut=center[None,:]
        Z=np.vstack([a*(p>q),np.minimum(np.maximum(cut+.5*a,0),a),
                     np.minimum(np.maximum(cut+.28*a,0),a),np.minimum(np.maximum(cut+.72*a,0),a)])
        S=np.rint((Z-Z.min(axis=1)[:,None])*UNIT).astype(np.int64)
        if theta:A=np.floor(-UNIT*np.log(np.exp(-theta*S/UNIT)@p)/theta).astype(np.int64)-3
        else:A=np.floor(S@p).astype(np.int64)-2
        b=np.ceil(UNIT*np.log(np.exp(S/UNIT)@q)).astype(np.int64)+3
        good=(A<=capA)&(S.max(axis=1)-b<=capB)&(b>=0)&(A>b)
        if not np.any(good):return None
        sel=np.argmax((A-b)*good)
        return dict(score=S[sel].tolist(),alpha=int(A[sel]),beta=int(b[sel]))

    def broaden(r):
        u=copy.deepcopy(r)
        i=u['i'];u['extra']=[];u['step_extra']=[]
        limit=[];ratios=[];tests=u['tests']
        for t in tests:
            A=max(x['alpha']for x in t['rows'])
            B=max(max(x['score'])-x['beta']for x in t['rows'])
            L=t['threshold']+B+193*A
            limit.append((A,B,L))
            ratios.extend(F(L*h,TICK*(a['alpha']-a['beta'])) for h,a in zip(u['step'],t['rows']))
        rate=max(ratios)
        for k in range(len(menus)):
            if k in (u['opt'],u['alt']):continue
            cols=[choose_more(i,t['j'],k,float(F(t['theta'])),A,B)for t,(A,B,L)in zip(tests,limit)]
            if any(row is None for row in cols):continue
            h=min(math.floor(rate*TICK*(row['alpha']-row['beta'])/L)for row,(A,B,L)in zip(cols,limit))
            if h<=0:continue
            u['extra'].append(k);u['step_extra'].append(min(TICK-1,h))
            for t,row in zip(tests,cols):t['rows'].append(row)
        return u

    def inspect(cards,cache,cut,rules,T,D,rebates,data,menus):
        rows=[];known=set()
        for pair in cards:
            i,j=pair['i'],pair['j']
            assert 0<=i<6 and 0<=j<6 and i!=j and (i,j)not in known
            rule=next(r for r in rules if r['i']==i)
            a=[rule['opt'],rule['alt']];w=[TICK-rule['w'],rule['w']]
            z=point((i,j),cut);ids=sorted([i,j])
            score=pair['score'];assert len(score)==2
            v=[[F(0),F(0)]for _ in range(2)]
            for h,line in enumerate(score):
                assert len(line)==2 and all(len(row)==4 for row in line)
                for column in zip(*line):
                    assert all(type(x)==int for x in column)
                    assert sum(z[k]*exp_up(F(x,TICK))for k,x in zip(ids,column))<=1
            gain=F(0)
            for s,k in enumerate(ids):
                L=[];U=[];cost=[]
                for h,m in enumerate(a):
                    p,g=data(k,menus[m]);b=[F(x,TICK)for x in score[h][s]]
                    L.append(sum(x*y for x,y in zip(p,b))/sum(p))
                    U.append(min(b)+D[k])
                    cost.append(T[k]*g)
                total=lambda b:sum(x*y for x,y in zip(w,b))
                use=min((L,U),key=total)
                for h,m in enumerate(a):
                    v[h][s]=math.floor((use[h]-cost[h])*10**13)
                gain+=z[k]*(total(use)-total(cost))
                if i==k or any(r['i']==k and any(t['j']==i for t in r['tests'])for r in rules):
                    gain+=z[k]*T[k]*sum(x*rebates.get((k,m),0)for x,m in zip(w,a))
            assert gain>=0,(i,j,float(gain/TICK))
            known.add((i,j));rows.append(v)
        return known,rows

    def conic(groups,tax,g,U,margin=7.e-7,free=None):
        lin=[];ex=[];n=0
        def var(m):
            nonlocal n
            y=np.arange(n,n+m);n+=m;return y
        t=var(6);D=var(6);rho=var(6)
        # An extra nonnegative f_i=t_i times an increase in the screening charge
        # enters both the logarithmic initial capital and every eligible edge linearly.
        extra={};step={};extra_charge={}
        for rule in (free or []):
            i=rule['i'];extra[i]=int(var(1)[0]);extra_charge[i]=float(F(rule['factor']))
            lin.extend([({extra[i]:1.},0.),({extra[i]:-1.,t[i]:48.},0.)])
            acts=[rule['opt'],rule['alt']]+rule.get('extra',[])
            for a,h in zip(acts,rule['step']+rule.get('step_extra',[])):step[i,a]=h/TICK
        for i in range(6):
            lin.extend([({t[i]:1.},-.012),({t[i]:-1.},.8),({D[i]:1.},-.0001),({D[i]:-1.},.85)])
            start={D[i]:193.,t[i]:tax[i]-U}
            if i in extra:start[extra[i]]=extra_charge[i]
            ex.append(((start,0.),({},1.),({rho[i]:1.},0.)))
        cache={};bridges={}
        def raw(menu,z,ids):
            s=var(4*len(ids)).reshape(-1,4);v=var(4*len(ids)).reshape(-1,4)
            for k,i in enumerate(ids):
                for y in range(4):
                    ex.append((({s[k,y]:1.},0.),({},1.),({v[k,y]:1.},0.)))
            for y in range(4):lin.append(({v[k,y]:-float(z[i])for k,i in enumerate(ids)},1.-1e-7))
            return s
        for mode,z,w in groups:
            ids=[i for i in range(6)if z[i]]
            coef={}
            if type(mode)==tuple and mode and mode[0]=='bridge':
                owner=mode[1]
                assert len(w)==2 and len(ids)==2 and owner in ids
                other=next(i for i in ids if i!=owner)
                r=var(len(ids))
                clean=[{r[k]:-1.}for k,i in enumerate(ids)]
                dirty=[{r[k]:-1.,D[i]:1.}for k,i in enumerate(ids)]
                mats={}
                for m,weight in w:
                    h=weight/TICK;s=raw(m,z,ids);v=var(len(ids))
                    mats[m]=s
                    for k,i in enumerate(ids):
                        clean[k].update(dict(zip(s[k],h*P[m,i])))
                        dirty[k][v[k]]=h
                        for y in range(4):lin.append(({s[k,y]:1.,v[k]:-1.},0.))
                        use=owner==i or i in mode[2]
                        cost=g[m,i]if use else G[m,i]
                        if use and i in extra:coef[extra[i]]=coef.get(extra[i],0.)+float(z[i])*h*step.get((i,m),0.)
                        coef[t[i]]=coef.get(t[i],0.)-float(z[i])*h*cost
                for k,i in enumerate(ids):
                    lin.append((clean[k],0.));lin.append((dirty[k],0.))
                    coef[r[k]]=float(z[i])
                bridges[owner,other]=(z,mats)
            else:
                for menu,weight in w:
                    key=menu,z
                    if key not in cache:
                        s=raw(menu,z,ids);r=var(len(ids))
                        for k,i in enumerate(ids):
                            lin.append(({**dict(zip(s[k],P[menu,i])),r[k]:-1.},0.))
                            for y in range(4):lin.append(({s[k,y]:1.,D[i]:1.,r[k]:-1.},0.))
                        cache[key]=(r,s)
                    r,s=cache[key]
                    for k,i in enumerate(ids):
                        a=weight/TICK*float(z[i])
                        coef[r[k]]=a
                        use=isinstance(mode,tuple)and i in mode
                        coef[t[i]]=coef.get(t[i],0.)-a*(g[menu,i] if use else G[menu,i])
                        if use and i in extra:coef[extra[i]]=coef.get(extra[i],0.)+a*step.get((i,menu),0.)
            lin.append((coef,-margin))
        row=[];col=[];val=[];rhs=[]
        for co,b in itertools.chain(lin,*ex):
            row.extend([len(rhs)]*len(co));col.extend(co);val.extend(-a for a in co.values());rhs.append(b)
        A=sp.csc_matrix((val,(row,col)),shape=(len(rhs),n));c=np.zeros(n);c[rho]=1.
        settings=clarabel.DefaultSettings();settings.verbose=False;settings.max_threads=1
        settings.tol_gap_abs=settings.tol_gap_rel=settings.tol_feas=1e-9
        settings.max_iter=115
        sol=clarabel.DefaultSolver(sp.csc_matrix((n,n)),c,A,np.array(rhs),[clarabel.NonnegativeConeT(len(lin))]+[clarabel.ExponentialConeT()for _ in ex],settings).solve()
        x=np.array(sol.x)
        assert x.shape==(n,)and min(x[:12])>0 and str(sol.status)in ('Solved','AlmostSolved','InsufficientProgress'),str(sol.status)
        basic=x[:12],{k:x[s]for k,(_,s)in cache.items()},{k:(z,{a:x[s]for a,s in mats.items()})for k,(z,mats)in bridges.items()}
        if not free:return basic
        raised=[]
        for rule in free:
            i=rule['i'];amt=max(0,round(x[extra[i]]*TICK/x[i]))
            raised.append(dict(rule,charge=rule['charge']+amt))
        return (*basic,raised)

    def optimize_joint(groups,tax,g,U,steps=7):
        for _ in range(steps):
            x,cache,mats=conic(groups,tax,g,U)
            q=root(x,tax)
            if abs(q-U)<.002:break
            U=q
        return x,cache,q,mats

    def near_table(mats,rules):
        out=[]
        for (i,j),(z,a)in mats.items():
            r=next(u for u in rules if u['i']==i)
            v=np.array([float(s)for s in z if s])
            B=[]
            for m in [r['opt'],r['alt']]:
                S=a[m].copy()
                S-=np.maximum(0.,np.log(v@np.exp(S)))[None,:]
                B.append(np.floor((S-1.e-9)*TICK).astype(np.int64).tolist())
            out.append(dict(i=i,j=j,score=B))
        return out

    def setup_joint(rules,q,exact=True):
        _,g,R=rowset(rules,q)
        for r in rules:
            i=r['i']
            for a,h in zip(r.get('extra',[]),r.get('step_extra',[])):g[a,i]-=h*r['charge']/TICK**2
        def alive(z):
            return tuple(r['i']for r in rules if z[r['i']] and any(z[t['j']]for t in r['tests']))
        R=[(('bridge',mode-2,alive(z))if mode>=2 else alive(z),z,w)for mode,z,w in R]
        tax=combined_tax(rules)if exact else approx_tax(rules)
        return np.array(tax,float),g,R,tax

    def complete(rules,q,x,u,rows,active,cache,mats,tax):
        obj=document(rules,x,u,q,[r for r in rows if not(isinstance(r[0],tuple)and r[0]and r[0][0]=='bridge')],active,[],cache)
        obj['bridges']=near_table(mats,rules)
        obj['tax']=list(map(str,tax));obj['U']=upper_for(obj['t'],obj['D'],tax)
        return obj

    def approx_tax(rules):
        p=np.full(6,5*math.exp(-26))
        v=np.zeros(6)
        for r in rules:
            v[r['i']]=float(F(r['factor']))*r['charge']/TICK
            for t in r['tests']:p[t['j']]+=math.exp(-r['confidence'])
        return v+np.ceil(1000063*p*np.max(G,axis=0)*1.e8)/1.e8

    def interior(rules,g,x):
        def available(z):
            return tuple(r['i']for r in rules if z[r['i']] and any(z[t['j']]for t in r['tests']))
        def credit(z):
            return sum((G[:,i]-g[:,i])*x[i]*float(z[i])for i in available(z))
        return available,credit

    def margins(rules,g,x,q,fineness=False):
        vals=[F(1,2),F(3,5),F(7,10),F(4,5),q]
        if fineness:vals+= [F(11,20),F(13,20),F(3,4),F(17,20)]
        points=[]
        for a in vals:
            if a>q:continue
            for i,j in permutations(range(6),2):
                if a==F(1,2)and i>j:continue
                points.append(point((i,j),a))
        available,credit=interior(rules,g,x)
        # Cheap pair search only. The final cell test remains exhaustive.
        raw=value(P,G,np.asarray(points,float),x,82)
        violated=[]
        for z,row in zip(points,raw):
            a=row+credit(z);best=int(np.argmax(a))
            score=a[best]
            if score<6.e-7:
                violated.append((score,available(z),z,((best,TICK),)))
        return sorted(violated)

    def adjust(rules,q,seed,rounds=3,steps=5,tight=False):
        tax,g,R,_=setup_joint(rules,q,False)
        groups=list(R)
        for k in range(rounds+1):
            x,cache,u,mats=optimize_joint(groups,tax,g,seed,steps=steps)
            seed=u
            bad=margins(rules,g,x,q,tight)
            if not bad or k>=rounds:break
            taken=set();added=[]
            for val,mode,z,w in bad:
                labels=tuple(i for i in range(6)if z[i])
                if labels in taken or (mode,z,w)in groups:continue
                added.append((mode,z,w));taken.add(labels)
                if len(added)>=6:break
            if not added:break
            groups.extend(added)
        violation=abs(min(0.,bad[0][0]))if bad else 0.
        return u,x,cache,mats,groups,g,violation

    def variable(groups,tax,g,U,rules,steps=5):
        for _ in range(steps):
            x,cache,mats,raised=conic(groups,tax,g,U,free=rules)
            q=root(x,approx_tax(raised))
            if abs(q-U)<.004:break
            U=q
        return x,cache,q,mats,raised

    def improve_fees(rules,q,seed,rounds=3):
        tax,g,R,_=setup_joint(rules,q,False)
        groups=list(R)
        for it in range(rounds+1):
            x,cache,u,mats,raised=variable(groups,tax,g,seed,rules)
            _,newg,_,_=setup_joint(raised,q,False)
            bad=margins(raised,newg,x,q,False)
            seed=u
            if not bad or it>=rounds:break
            add=[];seen=set()
            for err,mode,z,w in bad:
                key=tuple(i for i in range(6)if z[i])
                if key in seen or (mode,z,w)in groups:continue
                add.append((mode,z,w));seen.add(key)
                if len(add)>=7:break
            if not add:break
            groups.extend(add)
        return u,raised,x

    def two_menus(A,margin):
        chosen=np.unique(np.r_[A.argmax(axis=1),A.min(axis=0).argmax()])
        if len(chosen)<2:return None
        i,j=np.triu_indices(len(chosen),1)
        x=chosen[i];y=chosen[j]
        d=A[:,x]-A[:,y]
        h=margin*1.05-A[:,y]
        w=h/np.where(d!=0,d,1.)
        lo=np.maximum(0.,np.where(d>0,w,-1).max(axis=0))
        hi=np.minimum(1.,np.where(d<0,w,2).min(axis=0))
        gain=hi-lo;gain[np.any((d==0)&(h>0),axis=0)]=-1.
        k=gain.argmax()
        if gain[k]<1.e-7:return None
        r=round(TICK*(lo[k]+hi[k])/2)
        if r<=0 or r>=TICK:return None
        if np.min(A[:,x[k]]*r+A[:,y[k]]*(TICK-r))<margin*TICK:return None
        return ((int(x[k]),r),(int(y[k]),TICK-r))

    def subdivide(mode,x,g,q,deadline,margin=3.e-7,credit=None):
     reward=g if mode else G
     cache={};scores=[];bad=set();nleaf=0
     def val(z):
        if z not in cache:
            cache[z]=value(P,reward,np.array([z],float),x,250)[0]
            if credit is not None:cache[z]+=credit(z)
        return cache[z]
     def visit(cell,depth=0):
        nonlocal nleaf
        if len(bad)>12:return None
        if time.monotonic()>deadline or nleaf>5300 or len(cache)>1500:raise TimeoutError('subdivision guard')
        A=np.array([val(z)for z in cell])
        low=A.min(axis=0)
        weights=None
        if low.max()>=margin:
            weights=((int(np.argmax(low)),TICK),)
        elif A.max(axis=1).min()<=margin*1.2:
            for j in np.flatnonzero(A.max(axis=1)<=margin*1.2):
                bad.add((mode,cell[j],((int(np.argmax(A[j])),TICK),)))
            return None
        if weights is None:
            weights=two_menus(A,margin)
        if weights is None:
            K=len(A)
            ans=linprog(np.r_[np.zeros(84),-1.],A_ub=np.c_[-A*1000,np.ones(K)],b_ub=np.zeros(K),A_eq=[np.r_[np.ones(84),0]],b_eq=[1.],method='highs',options={'threads':1})
            if ans.success and -ans.fun>margin*1000*1.1:
                w=np.maximum(0,np.rint(ans.x[:-1]*TICK)).astype(np.int64);w[w.argmax()]+=TICK-w.sum()
                if np.min(A@w)>margin*TICK:
                    weights=tuple((int(a),int(w[a]))for a in np.flatnonzero(w))
        if weights:
            scores.extend((mode,z,weights)for z in cell);nleaf+=1
            return {str(a):w for a,w in weights}
        if depth>18 or len(cache)>2400:
            bad.add((mode,cell[int(A.max(axis=1).argmin())],((int(low.argmax()),TICK),)))
            return None
        B=np.minimum(A[None,:,:],A[:,None,:]).max(axis=2)
        if B.min()>margin:
            keep=low>low.max()-.001
            F1=(A[:,keep]>margin).astype(float)
            v=np.array(cell,float);dist=np.linalg.norm(v[:,None,:]-v[None,:],axis=2)
            B=-(1.+np.abs(F1[:,None,:]-F1[None,:,:]).sum(axis=2))*dist
        B[np.tril_indices(len(A))]=1.e6
        i,j=map(int,np.unravel_index(B.argmin(),B.shape))
        a=cell.copy();b=cell.copy();a[i]=b[j]=tuple((s+t)/2 for s,t in zip(cell[i],cell[j]))
        return [i,j,visit(a,depth+1),visit(b,depth+1)]
     orders=permutations(range(6)if mode else (0,1,2,4,5))
     trees=[visit(poly(order,q))for order in orders]
     return trees,list(dict.fromkeys(scores)),bad,nleaf,len(cache)

    def audit(b):
        d=load();opts,data=values(d)
        U=F(b['U']);cut=F(b['q']);T=list(map(F,b['t']));D=list(map(F,b['D']))
        assert F(1,2)<cut<1 and min(T)>0 and min(D)>=0 and len(T)==len(D)==6
        menus=list(combinations(range(9),3));rules=b['rules'];cache={}
        charges,rebates,penalties=ledger(rules,menus,opts,data)
        tax=[x+y for x,y in zip(charges,penalties)]
        assert list(map(F,b['tax']))==tax
        known,bundle=inspect(b['bridges'],cache,cut,rules,T,D,rebates,data,menus)
        assert sum(exp_up(193*h+(v-U)*t) for h,t,v in zip(D,T,tax))<=1
        public_rows=[]
        def quant(q):return math.floor(q*10**13)
        for a,v,score in b['scores']:
            assert type(a)==int and 0<=a<len(menus)
            u=tuple(map(F,v));assert len(u)==6 and min(u)>=0 and sum(u)==1
            m=menus[a];ix=[i for i in range(6)if u[i]];z=[u[i]for i in ix]
            A=tuple(tuple(F(x,TICK)for x in line)for line in score)
            assert len(A)==len(ix)
            profit=F(0);part=[]
            for w,i,row in zip(z,ix,A):
                p,g=data(i,m);assert len(row)==4
                unit=min(sum(x*y for x,y in zip(row,p))/sum(p),min(row)+D[i])-g*T[i]
                profit+=w*unit;part.append(quant(unit))
            for row in zip(*A):
                val=sum(w*exp_up(x)for w,x in zip(z,row));assert val<=1
            assert (a,u) not in cache
            cache[a,u]=profit;public_rows.append(part)
        def check(weights,z,active_i=None):
            assert sum(weights.values())==TICK and all(type(w)==int and w>0 for w in weights.values())
            score=sum(w*cache[a,z]for a,w in weights.items())
            for r in rules:
                i=r['i']
                if i==active_i or (z[i] and any(z[t['j']]for t in r['tests'])):
                    score+=sum(w*z[i]*T[i]*rebates.get((i,a),0)for a,w in weights.items())
            assert score>=0,(active_i,float(score/TICK))
        for i,j in permutations(range(6),2):
            a=menus.index(opts[i]);z=point((i,j),cut)
            rule=next((r for r in rules if r['i']==i),None)
            if rule is not None:
                if (i,j)not in known:check({a:TICK-rule['w'],rule['alt']:rule['w']},z,i)
                if j in {t['j']for t in rule['tests']}:continue
            check({a:TICK},z)
        def walk(region,node):
            if isinstance(node,list):
                i,j,l,r=node;assert type(i)==type(j)==int and 0<=i<j<len(region)
                a=region.copy();b=region.copy()
                a[i]=b[j]=tuple((x+y)/2 for x,y in zip(region[i],region[j]))
                return walk(a,l)+walk(b,r)
            weights={int(k):v for k,v in node.items()}
            for v in region:check(weights,v,"interior")
            return 1
        cells=b['screens'];assert len(cells)==720
        count=0
        for order,node in zip(permutations(range(6)),cells):
            cell=[point(order[:k],r)for k in range(2,7)for r in [cut,F(1,k)]]
            count+=walk(cell,node)
        assert d["periods"]==1000063 and F(2*d["periods"],10**13)/min(T)<F(1,10000)
        assert max(T)<=1
        slop=F(math.ceil(F(d['periods'],10**11)/min(T)*10**8),10**8)
        return float(U+slop)

    class Store:
        def __init__(self):
            self.best=initial_upper
            self.policy=None
        def try_one(self,obj,tag):
            if float(obj['U'])>=self.best:return False
            upper=audit(json.loads(json.dumps(obj)))
            if upper>=self.best:return False
            self.best=upper
            self.policy=obj
            return True

    def explore(st,stop,store,base):
        q=F(base['q'])
        R=[broaden(u)for u in base['rules']]
        def check(rules,q,seed,title):
            if now()>stop-18:return
            try:
                u,x,cache,mats,groups,g,err=adjust(rules,q,seed,rounds=3,steps=5,tight=True)

                if u>store.best+.1:return
                _,g,R0,tax=setup_joint(rules,q,True)
                for trial in range(5):
                    if now()>stop-13:return
                    if trial:x,cache,u,mats=optimize_joint(groups,approx_tax(rules),g,u,steps=6)
                    if u>=store.best:break
                    active,credit=interior(rules,g,x)
                    act,rows,bad,leaves,L=subdivide(1,x,G,q,min(stop-10,now()+32),credit=credit)

                    if not bad:
                        if now()>stop-7:return
                        obj=complete(rules,q,x,u,R0+rows,act,cache,mats,tax)
                        store.try_one(obj,title)
                        break
                    more=[(active(z),z,w)for _,z,w in bad if (active(z),z,w)not in groups]
                    if not more:break
                    groups.extend(more)
            except TimeoutError:pass
            except Exception:pass
        check(R,q,store.best,'all_menu')
        def flex(rules,cut,tag):
            if now()>stop-30:return
            try:
                u,tuned,x=improve_fees(rules,cut,store.best)

                if u<store.best:check(tuned,cut,u,tag)
            except Exception:pass
        flex(R,q,'variable_credit')

    P,G=map(lambda a:np.array(a,float),data())
    P=P[:,46:].transpose(1,0,2).copy();G=G[:,46:].T.copy()
    opts=np.argmin(G,axis=0)
    opts_private,data_private=values(load());menus=list(combinations(range(9),3))
    st=now();end=st+seconds;store=Store()
    options=[convert(h)for h in (17,18,16,15,19,20)]
    base=min(options,key=lambda u:float(u['U']))
    store.try_one(base,'one_sided')
    if now()<end-72:explore(st,end-45,store,base)
    return store.best,store.policy
