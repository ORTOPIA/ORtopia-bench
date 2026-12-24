import math,sys
from fractions import Fraction as F
from collections import Counter
def limits(a):
    return F(a['cash_spread']),F(a['trade_spread'])

def ledger(a,r,w,t):
    A = F(r['acquisition'])
    terms = a['pooled_terms']
    weight = r['price']*F(r['volume'])
    return (w-A,t-A),{
        ('cash_budget',r['site']):weight*(w-F(terms['cash_factor'])*A),
        ('deferred_premium',r['site']):weight*(F(terms['premium_floor'])-t+w),
        ('trade_ceiling',r['sku']):weight*(t-F(terms['trade_factor'])*A),
        ('cash_floor',r['sku']):weight*(F(terms['cash_floor'])*A-w)}


def compute_upper_bound(a, pinfo, remaining):
    rows=a["rows"];E=a["edges"];n=len(rows)
    from heapq import heappush,heappop
    from math import isqrt,ceil,floor
    import numpy as np
    from scipy.special import gammaincc,gammainccinv
    S=10**12
    K=[r['shape'] for r in rows]
    N=np.array(K)
    A=[F(r['acquisition'])for r in rows]
    C=[floor(F(r['c'])*S)for r in rows]
    R=[floor(F(r['K'])*K[i]*S/F(r['volume'])) for i,r in enumerate(rows)]
    Z=[r['price']*F(r['volume'])/K[i]for i,r in enumerate(rows)]
    cash=np.array(R,dtype=float)/S

    from functools import lru_cache
    from math import exp,lgamma,log as ln
    from scipy.special import gammaincc,gammainccinv
    # Reuse the already archived *prices*, never use a restricted solver value as a bound.
    assert pinfo['scale']==S and 'edges' in pinfo
    P=[F(0)for _ in rows];B=P.copy()
    constant=0
    for kind,k,v in pinfo['edges']:
        i,j=E[k];prices=(P,B)[kind]
        prices[i]+=v;prices[j]-=v
        constant+=ceil(abs(v)*limits(a)[kind]+v*(A[i]-A[j]))
    prices={(kind,key):v for kind,key,v in pinfo['pools']}
    freq=Counter()
    for i,r in enumerate(rows):
        b=ledger(a,r,F(0),F(0))[1]
        c=ledger(a,r,F(1),F(0))[1]
        d=ledger(a,r,F(0),F(1))[1]
        freq.update(b.keys())
        for key,val in b.items():
            v=prices.get(key,0)
            if v:
                constant+=ceil(-v*val);P[i]+=v*(c[key]-val);B[i]+=v*(d[key]-val)
    assert constant==pinfo['constant'] and all(v>=0 and freq[key]>1 for key,v in prices.items())
    def up(x,y):return -((-x)//y)
    @lru_cache(160000)
    def kernel(k,x):
            # Outward E=exp(-x), S_k(x), f(x), I(x). x in [0, 70].
            T0=S**4
            l=u=el=eu=T0
            for j in range(1,20):
                l=l*x//(16*j*S)
                u=up(u*x,16*j*S)
                el+=l;eu+=u
            assert 2*x<=20*16*S
            eu+=u
            lo=T0*T0//eu;hi=up(T0*T0,el)
            for _ in range(4):
                lo=lo*lo//T0;hi=up(hi*hi,T0)
            l=u=L=U=S
            loI=hiI=k*S
            for j in range(1,k):
                l=l*x//(j*S);u=up(u*x,j*S)
                L+=l;U+=u
                loI+=(k-j)*l;hiI+=(k-j)*u
            return lo*L//T0,min(S,up(hi*U,T0)),lo*l//T0,up(hi*u,T0),max(0,k*S-up(hi*hiI,T0)),min(x,k*S-lo*loI//T0)
    def optimize(i,levels):
        D=floor(P[i]/Z[i]);T=floor(B[i]/Z[i]);k=K[i];c=C[i];cash=R[i]
        kk=k*S
        def stats(x):return kernel(k,x)
        @lru_cache(None)
        def range_b(b):
            lo,hi,fl,fh,il,ih=stats(b)
            a0=max(c,lo-up(b*fh,4*S))
            a1=min(S,hi-b*fl//(4*S))
            V=(3*il+b*lo//S)//4
            W=up(3*ih+up(b*hi,S),4)
            if a1<c:return None
            # Effective liquid resources Ieff=(K+B)/phi-b.
            return a0,a1,max(cash,(cash+V)*S//a1-b),up((cash+1+W)*S,a0)-b,V
        @lru_cache(None)
        def root(w,c0,bank):
            if w==S and not bank:return 0
            t=w/S;cash0=c0/S
            q=float(gammainccinv(k,t));left=0;right=48
            fact=math.factorial(k-1)
            for _ in range(9):
                z=max(0.,t*q-cash0)
                sq=gammaincc(k,q);sz=gammaincc(k,z)
                fq=q**(k-1)*exp(-q)/fact;fz=z**(k-1)*exp(-z)/fact
                if bank:
                    gz=z*fz/sz
                    f=(1-.25*gz)*sq-t
                    der=-(1-.25*gz)*fq-.25*t*sq*fz/sz*(k-z+gz)
                else:
                    f=sq-t*sz
                    der=-fq+t*t*fz
                if abs(f)<1e-11:break
                if f>0:left=q
                else:right=q
                alt=q-f/der if der<0 else -1
                q=alt if left<alt<right else (left+right)*.5
            u=ceil(q*S)+10**6
            def ok(Q):
                z=max(0,w*Q//S-c0)
                sl,sh,fl,fh,il,ih=stats(z)
                if bank:
                    # b>=w*q-K, g increasing. Therefore (1-g(z)/4) S(q) >= w at an actual bank order.
                    return stats(Q)[1]*(4*S-z*fl//max(1,sh))<=w*4*S
                z=max(0,up(w*Q,S)-c0)
                return stats(Q)[1]*S<=w*stats(z)[0]
            if not ok(u):
                left=u;u=35*S
                # If exp(-x) underflows our fixed-point interval use the verified
                # Poisson ratio test for q=35, or enlarge the coarser branch.
                if not ok(u):
                    u=60*S
                    if k>20 or w*5<S:raise ArithmeticError('uncertified broad bracket')
                    # For all k<=20, w>=0.2, K>=0.1k, prove mixed bracket directly.
                    z=0 if bank else max(0,up(w*u,S)-c0)
                    num=den=term=termz=S
                    for j in range(1,k):
                        term=up(term*u,j*S);termz=termz*z//(j*S)
                        num+=term;den+=termz
                    expL=p=S
                    for j in range(1,30):
                        p=p*(u-z)//(16*j*S);expL+=p
                    for j in range(4):expL=expL*expL//S
                    if not num*S*S<=w*den*expL:raise ArithmeticError('bracket')
                for _ in range(25):
                    mid=(left+u)//2
                    if ok(mid):u=mid
                    else:left=mid
            return u
        heap=[]
        def bank(l,h):
            q=root(l,cash+1,True)
            g=D+max(T,0)
            # The same cash quote multiplies the demand and the price.
            val=max((w-c)*q-g*w for w in (l,h))-min(T,0)*S
            heappush(heap,(-val,0,l,h,0,0))
        def mixed(l,h,r,s):
            bm=range_b(r)
            if bm is None:return
            a0,a1,Kmin,_,bl=bm
            l=max(l,c*S//a1)
            if l>h:return
            # For any fixed Q the function w*survival((w*Q-Kmin)+)
            # is log-concave, so its minimum on the trade interval is attained
            # at an endpoint. IFR also makes survival(Q)/survival(wQ-Kmin)
            # decreasing in Q. Bracket BOTH endpoints with integer arithmetic.
            q=max(root(l,Kmin,False),root(h,Kmin,False))
            if h*q<(Kmin+r)*S:return
            cMin=(cash+bl)*(S-a1)*S//a1
            bs=range_b(s)
            philo=c if bs is None else bs[0]
            # For Q<=q the trade haircut on z-b is bounded below by its value on
            # [s, min(k,l Q-Emax)]_+ . Its slope is bounded by an Erlang-density envelope.
            slope=0
            loss=0
            if bs:
                z=min(kk,l*q//S-bs[3])
                if z>s:
                    sl,sh,fl,fh,il,ih=stats(z)
                    Jz0=z-ih;Js1=s-stats(s)[4]
                    loss=max(0,((z-s)*(S-sh)+(Jz0-Js1)*S)//2)
                    density=stats(min(z,(k-1)*S))[3]
                    slope=up(l*(S-sl+up((z-s)*density,2*S)),S)
            # Loss at the order enclosure q is a lower bound for the
            # simplified haircut. Its derivative is bounded by slope on [0,q].
            # For fixed Q and fixed discount phi, the remaining expression
            # is affine in trade quote w, hence maximize at the endpoints.
            # For each endpoint we may subtract min(1,(w-c)/slope)*loss.
            def endpoint(w):
                lost=loss if slope<=w-c else loss*(w-c)//slope
                coeff=T*S+D*(philo if D>=0 else a1)
                plain=-cMin-(coeff*w//S)
                # -a*(1-phi)/phi-D*w*phi, a=cash+B(b), phi<=1.
                # Maximize explicitly over phi. Use a rounded DOWN square root.
                aa=cash+bl
                trade=-D*w if D*w<=aa*S else aa*S-2*isqrt(aa*D*w*S)
                return (w-c)*q-lost+min(plain,trade-T*w)
            val=max(endpoint(l),endpoint(h))
            heappush(heap,(-val,1,l,h,r,s))
        bank(c,S)
        mixed(c,S,0,kk)
        results=[]
        for j in range(max(levels)+1):
            if j in levels:results.append(ceil(-heap[0][0]*Z[i]/S))
            if j==max(levels):break
            val,kind,l,h,r,s=heappop(heap)
            if kind==0:
                m=(l+h)//2
                bank(l,m);bank(m,h)
            elif (h-l)*k*6>=s-r:
                m=(l+h)//2
                mixed(l,m,r,s);mixed(m,h,r,s)
            else:
                m=(r+s)//2
                mixed(l,h,r,m);mixed(l,h,m,s)
        return results
    assert F(a['alpha_b'])==F(1,4) and F(a['alpha_t'])==F(1,2)
    # Allocate work according to price*volume, with a per-row floor. Always
    # include every row. The certificate records the realized budgets so
    # that integer enclosure replay does not depend on machine load.
    weights=np.array([float(v*k)**.52 for v,k in zip(Z,K)])
    weights=np.clip(weights/weights.mean(),.25,5.)
    suffix=np.cumsum(weights[::-1])[::-1]
    order=[];bounds=[];t0=remaining();effort=0
    for i in range(n):
        left=remaining()-72
        if left<1:raise TimeoutError('incomplete proof')
        speed=(effort+60000)/max(1.,t0-remaining()+20.)
        target=int(.91*left*speed*weights[i]/suffix[i])
        budget=max(48,min(7800,target))
        local=optimize(i,[budget])[0]
        effort+=budget;order.append(budget);bounds.append(local)
    assert len(bounds)==n
    total=constant+sum(bounds)
    q=F(total,S)
    v=float(q)
    if F(v)<q:v=math.nextafter(v,math.inf)
    return v
