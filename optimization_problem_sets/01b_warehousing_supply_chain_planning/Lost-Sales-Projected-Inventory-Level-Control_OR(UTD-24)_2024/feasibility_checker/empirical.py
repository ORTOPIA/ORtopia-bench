import math
import numpy as np
from fractions import Fraction
from functools import lru_cache
from decimal import Decimal,localcontext

@lru_cache(None)
def profile(sales):
    # Demand is zero at m=0 and otherwise Erlang(2m,2), with equal
    # probability for each observed weekly sales count m.
    assert len(sales)>0 and min(sales)>=0 and sum(sales)>0
    size=len(sales);n=2*max(sales)
    f=tuple(sum(2*j>k for j in sales)for k in range(n))
    conv=tuple(sum(2*(j+t)>k for j in sales for t in sales)for k in range(2*n))
    mu=Fraction(sum(sales),size)
    # E[min(D,D')] = integral_0^inf P(D>x)^2 dx. The scale x=z/2.
    q=sum(a*b*math.comb(i+j,i)*2**(2*n-i-j)for i,a in enumerate(f)for j,b in enumerate(f))
    common=Fraction(q,4*size*size*2**(2*n))
    return mu,f,conv,mu-common

def expected_excess(z,coef,mass):
    # E[(D-z)+] at rate 2 via a finite survival polynomial, preserving atom 0.
    if z>1000:
        # For shape<=92, exp(-2z) times the degree-91 polynomial is <1e-650.
        # The registered instances lie far below this regime.
        return Decimal(0)
    term=(-2*z).exp();value=Decimal(0)
    r=sum(coef)
    for i,w in enumerate(coef):
        value+=term*r
        r-=w;term*=2*z;term/=i+1
    return value/(2*mass)

@lru_cache(None)
def bound519(sales,penalty,u,hold):
    with localcontext() as ctx:
        ctx.prec=52
        m,f,conv,lower=profile(sales)
        n=len(sales);D=Decimal
        mu=D(m.numerator)/m.denominator;h=D(hold);p=D(penalty)/100
        U=D(str(u))
        assert U.is_finite() and U>=0 and h>0 and p>0
        all_lower=min(h,p)*D(lower.numerator)/lower.denominator
        if U==0:return tuple(map(float,(all_lower,p*mu,p*mu,0,0)))
        ell=expected_excess(U,f,n)
        jensen=h*(U-mu)+(h+p)*ell
        H=h*(U-mu)+(h+p)*expected_excess(U+mu,conv,n*n)
        # Empty state orders U at t=0. At t=1 inventory U and the
        # conditional projection is U-mu+E[(D-U)+].
        order=mu-ell
        assert 0<=order<=U+D('1e-32') and 0<all_lower<=jensen+D('1e-28') and jensen<=H+D('1e-28')
        return tuple(map(float,(all_lower,jensen,H,U,order)))

def stationary_batch(items,grid=56,steps=26):
    # Discretize ONLY for an interval computation. The decision and physical
    # state remain real. Output is bracketed by the contraction error below.
    count=len(items)
    if not count:return []
    N=max(2*max(v[0])for v in items)
    weights=np.zeros((count,N))
    params=np.array([[float(profile(s)[0]),u,p/100,h]for s,p,u,h in items])
    mu,U,p,h=params.T
    for j,(s,_,_,_)in enumerate(items):
        f=profile(s)[1];weights[j,:len(f)]=np.asarray(f)/len(s)
    diameter=U+mu
    state=diameter[:,None]*np.linspace(0,1,grid+1)
    def poly(u,coeff):
        # exp(-2u) sum_k c_k (2u)^k/k!
        a=np.zeros_like(u)
        for j in range(N-1,-1,-1):
            a*=u
            a*=2/(j+1)
            a+=coeff[:,j].reshape((count,)+(1,)*(u.ndim-1))
        return np.exp(-2*u)*a
    loss=poly(state,.5*np.cumsum(weights[:,::-1],axis=1)[:,::-1])
    shift=U[:,None]-(state-mu[:,None]+loss)
    # The exact trajectory lies in [0,K], E[J(K)]=U. On this
    # invariant set shift>=0. Grid centers above K occur only by
    # rounding. Extend the contractive map to them by clipping the
    # resulting next inventory (not the physical order) at zero.
    # Since all test cuts are nonnegative this leaves the CDF formula intact.
    cuts=(state[:,1:]+state[:,:-1])/2
    t=shift[:,:,None]+state[:,:,None]-cuts[:,None,:]
    cdf=poly(np.maximum(0,t),weights)
    cdf[t<=0]=1.
    cdf[cuts[:,None,:]<shift[:,:,None]]=0.
    kernels=np.diff(cdf,axis=2,prepend=0.,append=1.)
    assert np.min(kernels)>-1e-11
    v=np.zeros((count,1,grid+1));v[:,0,0]=1.
    for _ in range(steps):v=v@kernels
    assert np.max(np.abs(v.sum(axis=2)-1))<1e-9
    ell=(v[:,0]*loss).sum(1)
    error=diameter*(1/grid+2.**(-steps))
    center=h*(U-mu)+(h+p)*ell
    return list(zip(center,(h+p)*error))

def calculate(x,targets):
    assert len(targets)==len(x['profiles']) and x['lead_weeks']==1 and x['erlang_rate']==2
    assert all(type(u)in (float,int)and math.isfinite(u)and u>=0 for u in targets)
    items=[(tuple(sorted(r[3])),r[2],u,x['holding_cents'])for r,u in zip(x['profiles'],targets)]
    pending=sorted(set(t for t in items if 0<t[2]<=1000),key=lambda r:max(r[0]))
    q={}
    for j in range(0,len(pending),96):
        s=pending[j:j+96]
        q.update(zip(s,stationary_batch(s)))
    for item in items:
        all_lower,low,high,init,next_order=bound519(*item)
        if item in q:
            est,gap=q[item]
            low=max(low,est-gap-1e-7);high=min(high,est+gap+1e-7)
        assert all_lower<=low+1e-8 and low<=high+1e-8
        yield [all_lower,float(low),float(high),init,next_order]

def evaluate(x,d):
    assert x['scope_v14']=='independent_fixed_PIL' and set(d)=={'levels','bounds'}
    n=len(x['profiles']);assert n==len(d['bounds'])
    exact=0
    for i,ref in enumerate(calculate(x,d['levels'])):
        assert len(d['bounds'][i])==len(ref)
        assert all(math.isfinite(got)and math.isclose(got,want,rel_tol=1e-10,abs_tol=1e-8)for got,want in zip(d['bounds'][i],ref)),('row',i)
        exact+=d['levels'][i]==0
    return dict(value=None,row_count=n,zero_target_exact=exact,individual_results='decisions.bounds[i] = lower bound for unrestricted optimum, lower and upper bounds for fixed PIL cost, orders at reviews 0 and 1',point_values=False,optimality_checked=False)

def check(pid, instance, solution, scratch):
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0519' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
            raise ValueError("Wrong instance or candidate digest")
        if packet['scope']!='batch':raise ValueError('Wrong model scope')
        r=evaluate(json.loads(raw),packet['decisions'])
        assert isinstance(r,dict) and 'value'in r
        if r['value'] is not None:assert math.isfinite(float(r['value']))
        if 'batch'=='batch':assert r['value'] is None and int(r['row_count'])>0
        json.dumps(r,allow_nan=False)
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError) as exc:
        return {'passed':False,'category':'invalid_candidate','reason':str(exc)[:320]or 'Invalid original-model submission'}
    r=dict(r)
    if 'batch'=='blocked':
        assert r['value'] is None
        r.update(passed=False,category='certified_conflict',certificate_checked=True,optimality_checked=False,scope='model inconsistency certificate')
    else:
        r.update(passed=True,category='verified',scope='batch')
        r.setdefault('optimality_checked',False)
    return r
