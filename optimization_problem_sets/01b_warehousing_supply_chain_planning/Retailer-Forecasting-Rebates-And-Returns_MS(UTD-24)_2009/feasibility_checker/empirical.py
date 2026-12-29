"""Independent rebate contracts. No network constraints, support caps on decisions, or pooled balances."""
from fractions import Fraction as F
def curve(r):
    h,l=r['H'],r['L'];high=sum(y for _,y in h);low=sum(y for _,y in l)
    assert min(high,low)>0
    for tree in (h,l):assert all(type(d) is int and d>=0 and type(n) is int and n>0 for d,n in tree)
    a=F(high,high+low);b=1-a
    seq=sorted(set([0]+[u for u,n in h+l]))
    def mean(q,t,m):return F(sum(n*min(u,q)for u,n in t))/m
    def sale(q):
        H=mean(q,h,high);L=mean(q,l,low)
        return H,L,a*H+b*L
    for q in seq:
        assert low*sum(n for u,n in h if u<=q)<=high*sum(n for u,n in l if u<=q),'conditional CDF ordering'
    return F(r['p']),F(r['c']),a,b,seq,sale
def upper(z,k,plans=False):
    p,c,a,b,seq,sale=z
    assert p>0 and c>0 and k>=0
    # N: any non-negative r implies ex ante rent >=
    # max(0, a*p*Delta(q)-k/b). This bound is attained at r=0.
    # F: IC4 implies u_H-u_L >= p*Delta(q_L)+k/a. Combined
    # with IR2 this gives rent >= a*p*Delta(q_L).
    N=[];A=[];B=[];last=None
    def single(q):
        H,L,Y=sale(q);rent=max(F(0),a*p*(H-L)-k/b)
        N.append((p*Y-c*q-rent,q,p*Y-rent))
    for q in seq:
        H,L,Y=sale(q);g=a*b*p*(H-L)
        single(q)
        if last is not None and last[1]<k<g:
            single(last[0]+(q-last[0])*(k-last[1])/(g-last[1]))
        last=q,g
        A.append((a*(p*H-c*q),q))
        B.append((b*(p*L-c*q)-a*p*(H-L),-q))
    # Each bound is piecewise affine, nonincreasing above support;
    # q is never constrained to the listed breakpoints in evaluate().
    N0,qn,tn=max(N);(ha,qh),(lb,nql)=max(A),max(B);ql=-nql
    Fbound=ha+lb-k
    if not plans:return N0,Fbound
    if Fbound<=N0:return ['N',qn,0,tn],N0,Fbound
    H,L,_=sale(qh);H2,L2,_=sale(ql)
    assert qh>ql and H>L,('strict F bound needs a menu',qh,ql,H,L)
    uh=p*(H2-L2)+k/a
    rh=max(0,(uh+k/b)/(H-L)-p)
    return ['F',qh,rh,(p+rh)*H-uh,ql,0,p*L2],N0,Fbound
def verify_plan(z,k,d):
    p,c,a,b,seq,sale=z
    def plan(y):
        q,r,t=map(F,y);assert min(q,r,t)>=0
        S=sale(q)
        return ([(p+r)*v-t for v in S],[t-c*q-r*v for v in S])
    if d[0]=='N':
        assert len(d)==4
        u,v=plan(d[1:])
        assert u[2]>=0 and u[2]>=a*max(0,u[0])+b*max(0,u[1])-k,'N IR or IC'
        return v[2]
    assert d[0]=='F' and len(d)==7
    h,payH=plan(d[1:4]);l,payL=plan(d[4:7])
    assert h[0]>=l[0] and l[1]>=h[1] and min(h[0],l[1])>=0,'IC1,IC2,IR1,IR2'
    net=a*h[0]+b*l[1]-k
    assert net>=max(h[2],l[2],0),'IC3,IC4,IR3'
    return a*payH[0]+b*payL[1]
def evaluate(x,d):
    assert x['problem_id']=='P0471' and set(d)=={'contracts','certify'} and type(d['certify']) is bool
    assert type(d['contracts']) is list and len(d['contracts'])==len(x['rows'])>0
    k=F(x['forecast_cost']);assert k>=0
    count=0
    for i,(row,item) in enumerate(zip(x['rows'],d['contracts'])):
        z=curve(row)
        assert type(item) is list and len(item) in (5,8)
        assert F(item[-1])==verify_plan(z,k,item[:-1]),('manufacturer profit',i)
        if d['certify']:
            n,f=upper(z,k)
            assert F(item[-1])==max(n,f) and item[0]==('F' if f>n else 'N'),('bound or tie selection',i)
            # Strict F winners submitted as literal two regions of T^r.
            if item[0]=='F':assert F(item[1])>F(item[4])
        count+=item[0]=='F'
    return dict(value=None,row_count=len(x['rows']),objective_column='last entry of each contract, exact cents',forecast=count,no_forecast=len(x['rows'])-count,optimality_checked=d['certify'])

def _check_rows(pid, instance, solution, scratch):
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0471' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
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
        verdict['verified_components'] = [r[-1] for r in decisions['contracts']]
        verdict['objective_verified'] = True
    return verdict
