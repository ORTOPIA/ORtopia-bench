"""Model M, objective (21). Every row is one separate maximization over alpha."""
from fractions import Fraction as F
import math
def data(r):
    p,d,p2,d2,pd=map(F,r['moments'])
    f=F(r['f']);s2=d2-d*d;v=p2-p*p
    assert min(p,d,p2,d2,pd,f)>=0 and s2>0 and v>=0 and v*s2>=(pd-p*d)**2
    # On this input h'(w)>0 for h=-(w-f)Q'/Q. Verify the sufficient
    # inequality from these moments instead of assuming FOC sufficiency.
    assert 9*max(p/2-f,0)**2<8*p2/4
    s=math.sqrt(s2);p,d,p2,d2,pd,f=map(float,(p,d,p2,d2,pd,f))
    U=(p+(pd*d-s*math.sqrt(p2*d2-pd*pd))/d2)/2
    assert U>f
    beta=p2/4
    def state(w):
        a=p/2-w
        t=math.sqrt(beta-a*a);q=d+s*a/t
        pi=a*d-s*t+pd/2
        assert q>0 and pi>=-1.e-7
        h=(w-f)*s*beta/(q*t**3)
        return h,pi,q
    assert state(f)[0]==0 and abs(state(U)[1])<1.e-7
    # dPiS/dw = Q (1-gamma-h). For alpha<=0, h'>0 follows directly.
    # For alpha>0, beta-alpha^2-3(w-f)alpha =
    # beta+2alpha^2-3(p/2-f)alpha>0 by the checked bound above.
    def supplier(g):
        if g==1:return f
        if state(U)[0]<=1-g:return U
        lo,hi=f,U
        for _ in range(54):
            w=(lo+hi)/2
            if state(w)[0]<1-g:lo=w
            else:hi=w
        return (lo+hi)/2
    return p/2,f,U,state,supplier
def evaluate(x,d):
    assert x['problem_id']=='P0456' and type(d) is list and len(d)==len(x['rows'])>0
    interior=corner=diff=0
    for i,(r,entry) in enumerate(zip(x['rows'],d)):
        assert type(entry) is list and len(entry)==5 and all(type(a) in (int,float) and math.isfinite(a)for a in entry)
        a,w0,q,gamma22,obj=entry
        M,f,U,state,supplier=data(r)
        no_share=supplier(0)
        assert math.isclose(w0,no_share,abs_tol=1.e-9,rel_tol=1.e-11)
        assert M-no_share<=a<=M-f,('alpha outside (21)',i)
        w=M-a;h,pi,Q=state(w)
        assert math.isclose(q,Q,abs_tol=1.e-9,rel_tol=1.e-10)
        assert abs(gamma22-(1-h))<1.e-9 and math.isclose(h*pi,obj,rel_tol=1.e-10,abs_tol=1.e-9)
        # Theorem 4 specifies separate endpoints. Do not replace (21)
        # or (22) at a boundary by those endpoint conventions.
        if a==M-no_share:
            corner+=1;diff+=int(abs(gamma22)>1.e-8);g=0.
        elif a==M-f:
            corner+=1;g=1.
        else:
            interior+=1;g=1-h
        assert -1.e-9<=g<=1+1.e-9 and abs(supplier(g)-w)<1.e-7
    return dict(value=None,row_count=len(d),objective_column='decisions[i][4] = retailer equation (21)',interior=interior,endpoints=corner,endpoint_formula_conflicts=diff)

def _check_rows(pid, instance, solution, scratch):
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0456' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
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
        verdict['verified_components'] = [r[4] for r in decisions]
        verdict['objective_verified'] = True
    return verdict
