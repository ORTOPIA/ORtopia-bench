"""Full original (7) with internal-cash, bank-only and trade-credit responses."""
from fractions import Fraction as F
from collections import Counter
import math
def response(r,K0,ab,at,w_c,w_t):
    c0=F(r['c']);wc0=F(w_c);wt0=F(w_t);mu=F(r['volume']);K0=F(K0)
    assert 0<c0<=wc0<=wt0<=1 and K0>0 and mu>0 and 0<=ab<=1 and 0<=at<=1
    k=r['shape'];assert type(k)==int and k>=1
    wc,wt,c=map(float,(wc0,wt0,c0))
    rate=float(k/mu);K=float(K0*k/mu);gap=float(1-wc0);discount=float(1-wc0/wt0)
    fact=math.factorial(k)
    # Thresholds and quantities in the root search use rate-one Erlang units.
    def tail(v):
        term=math.exp(-v);total=term
        for j in range(1,k):
            term*=v/j;total+=term
        return total
    def cdf(v):
        if v>=k:return 1-tail(v)
        term=total=math.exp(-v)*v**k/fact
        j=k
        while term>total*1e-16:
            j+=1;term*=v/j;total+=term
        return total
    def xf(v):return math.exp(-v)*v**k/(fact//k)
    def phi(v):return tail(v)-ab*xf(v)
    def integral(v):return k*cdf(v)-xf(v)+v*tail(v)
    def loan(v):return (1-ab)*integral(v)+ab*v*tail(v)
    def root(fn,l,h):
        assert fn(l)>=-1e-12 and fn(h)<=1e-12
        for _ in range(55):
            v=(l+h)/2
            if fn(v)>0:l=v
            else:h=v
        return (l+h)/2
    if wc0==1:
        q=qc=b=t=0.;mode='cash'
    elif cdf(K/wc)>=gap:
        q=qc=root(lambda u:gap-cdf(u),0,K/wc);b=t=0.;mode='cash'
        assert abs(tail(q)-wc)<1.e-9 and wc*q<=K+1.e-9
    else:
        high=2.*k
        while discount-cdf(high)-ab*xf(high)>0:high*=2
        b0=root(lambda u:discount-cdf(u)-ab*xf(u),0,high) if discount else 0.
        def surplus(u):
            q0=(K+loan(u))/wc
            return (gap-cdf(q0))*tail(u)-ab*xf(u)*tail(q0)
        # Compare the bank-only solution against the marginal trade threshold,
        # using (2), (5) and (69), not an unnamed threshold alias.
        if surplus(b0)<=0 and b0>0:
            b=t=root(surplus,0,b0);q=qc=(K+loan(b))/wc;mode='bank'
            assert abs(tail(q)*(1-ab*xf(b)/tail(b))-wc)<1.e-9 and phi(b)+1.e-9>=wc/wt
        else:
            b=b0;qc=(K+loan(b))/wc
            def margin(y):
                t0=b+wt*(y-qc)
                return float(1-wt0)+wt*cdf(t0)-cdf(y) if y<k else tail(y)-wt*tail(t0)
            hi=max(2*qc,2.*k)
            while margin(hi)>0:hi*=2
            q=root(margin,qc,hi);t=b+wt*(q-qc);mode='mixed'
            assert abs(phi(b)-wc/wt)<1.e-9 and abs(tail(q)-wt*tail(t))<1.e-9
            C=(K+loan(b))/phi(b)-b
            assert abs((t+C)*tail(t)-q*tail(q))<1.e-8
        assert abs(wc*qc-K-loan(b))<1.e-8 and abs(t-b-wt*(q-qc))<1.e-8
        principal=loan(b)
        if principal>0:
            rb=b/principal-1
            assert rb>=-1.e-8 and abs((1+rb)*principal-b)<1.e-8
    assert 0<=qc<=q+1.e-8 and 0<=b<=t+1.e-8 and t<=q+1.e-8
    value=(-c*q+wc*qc+(1-at)*(integral(t)-integral(b)-(t-b)*tail(t))+(t-b)*tail(t))/rate
    if mode!='cash':
        alt=(K+integral(t)-c*q-ab*(integral(b)-b*tail(b))-at*(integral(t)-integral(b)-(t-b)*tail(t)))/rate
        assert math.isclose(alt,value,rel_tol=1.e-9,abs_tol=1.e-8)
    return [mode,q/rate,qc/rate,b/rate,t/rate,value]
def evaluate(x,d):
    o=x['original_credit']
    ab,at=map(float,map(F,[o['alpha_b'],o['alpha_t']]))
    assert x['problem_id']=='P0440' and type(d) is list and len(d)==len(x['rows'])==len(o['K'])>0
    modes=Counter();nonzero=0
    for i,(r,k,z) in enumerate(zip(x['rows'],o['K'],d)):
        assert type(z) is list and len(z)==8
        v=response(r,k,ab,at,z[0],z[1])
        assert v[0]==z[2] and all(type(a)in (int,float) and math.isfinite(a) and math.isclose(a,t,abs_tol=1.e-8,rel_tol=1.e-9) for a,t in zip(z[3:],v[1:])),('retailer response or (7)',i)
        modes[z[2]]+=1;nonzero+=int(z[5]>0)
    return dict(value=None,row_count=len(d),objective_column='decisions[i][7] = normalized profit at p=1',branches=dict(modes),positive_bank_threshold=nonzero)

def _check_rows(pid, instance, solution, scratch):
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0440' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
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

def check(pid, instance, solution, scratch):
    import json
    verdict = _check_rows(pid, instance, solution, scratch)
    if verdict.get('passed') is True:
        # _check_rows has independently validated every objective column.
        decisions = json.loads(solution.read_bytes())['decisions']
        verdict['verified_components'] = [r[7] for r in decisions]
        verdict['objective_verified'] = True
    return verdict
