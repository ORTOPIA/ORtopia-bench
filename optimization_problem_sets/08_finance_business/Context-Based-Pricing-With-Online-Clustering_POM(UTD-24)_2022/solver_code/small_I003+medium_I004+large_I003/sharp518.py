"""Certified per-environment oracle hull, never a jointly attainable
value vector for the unknown-catalog learner."""
import numpy as np
from decimal import Decimal as D,localcontext,ROUND_CEILING,ROUND_FLOOR
from solve import store

def go(d,tier,src,end):
    n=d['products'];rng=np.random.default_rng(d['seed'])
    assert d['periods']==2 and d['context_dimension']==1
    while True:
        a=rng.permutation(n)%3
        s=rng.choice([-1,1],size=n)
        group=np.stack([a,(a+s)%3,(a-s)%3])
        keys=[tuple(tuple(np.flatnonzero(row==k))for k in sorted(set(row),key=lambda k:np.flatnonzero(row==k)[0]))for row in group]
        if all(len(set(row))==3 for row in group)and len(set(keys))==3:break
    X=rng.uniform(-1,1,size=(2,n))
    W=rng.uniform(.75,1.25,n);W/=W.sum()
    assert np.min(W)>0 and abs(float(W.sum())-1)<1e-12
    L,U=map(D,d['price_interval'])
    assert L==1 and U==7 and n<=1000
    def format_bound(x,rounding):
        with localcontext() as c:
            c.prec=37;c.rounding=rounding
            return str(+x)
    with localcontext() as c:
        c.prec=75
        lo={};hi={};roots={}
        for w in range(3):
            lower=upper=D(0)
            rs=[]
            for binary in (False,True):
                value_low=value_high=D(0)
                params=[[D(x if binary else str(x))for x in row]for row in d['cluster_parameters']]
                assert all(abs(x)<4 for row in params for x in row) and all(row[2]<D('-.1')for row in params)
                for t in range(2):
                    for i in range(n):
                        u,v,z=params[int(group[w,i])]
                        A=u+v*D(float(X[t,i]));B=-z
                        l,r=L,U
                        # Strict monotone derivative sign. Convergence radius
                        # 10^-46 is far larger than the error of 75-digit exp.
                        for j in range(153):
                            p=(l+r)/2
                            q=1+(A-B*p).exp()-B*p
                            if abs(q)<D('1e-52'):
                                l=max(l,p-D('1e-49'))
                                r=min(r,p+D('1e-49'))
                                break
                            if q>0:l=p
                            else:r=p
                        m=D(float(W[i]))/(1+(B*l-A).exp())
                        value_low+=l*m
                        value_high+=r*m
                        if not binary:
                            rs.append([str(l),str(r)])
                if not binary:lower=value_low;upper=value_high
                else:lower=min(lower,value_low);upper=max(upper,value_high)
            roots[str(w)]=rs
            lo[str(w)]=format_bound(lower-D('1e-50'),ROUND_FLOOR)
            hi[str(w)]=format_bound(upper+D('1e-50'),ROUND_CEILING)
        # Same first product seen with positive probability in all worlds.
        prices=[roots[str(w)][0] for w in range(3)]
        assert max(D(p[0]) for p in prices)>min(D(p[1]) for p in prices)
    store('oracle_hull.json',dict(components=roots,lower=lo,upper=hi,
      proof='The view probability is independent of prices. Under each fixed world maximize each positive-weight revenue p*logistic(A-Bp) separately. The derivative sign is 1+exp(A-Bp)-Bp, strictly decreasing. On a root bracket [l,r] use the achievable l*demand(l) below and r*demand(l) above. Aggregate as exact binary view weights from the generator. Enclose both conventions for coefficients: decimal literals and binary64 inputs. No arithmetic noise from a rounded revenue logger is included in the mathematical objective. First-product optimal price brackets are disjoint for at least two worlds. Thus no single uninformed policy achieves all components simultaneously.'))
    return dict(lower_bound=lo,upper_bound=hi,method='separate high-precision catalog oracle hulls, common pre-observation attainment ruled out',
        global_optimum_proved=False,componentwise_only=True)

