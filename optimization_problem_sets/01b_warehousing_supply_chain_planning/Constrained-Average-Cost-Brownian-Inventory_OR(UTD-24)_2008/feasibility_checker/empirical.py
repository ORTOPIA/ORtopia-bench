from decimal import Decimal as D,localcontext
import math

def compare(x,d):
    rows=x['reviews']
    assert x['scope_v14']=='independent_stationary_bands' and set(d)=={'bands'} and len(rows)==len(d['bands'])
    with localcontext() as ctx:
        ctx.prec=60
        K,L,k,ell,hnum,hden=map(D,x['cost_v14'])
        h=hnum/hden
        assert K>0 and L>0 and k>=0 and ell>=0 and h>0
        N=D(x['window'])
        for index,((branch,date,A,B),band) in enumerate(zip(rows,d['bands'])):
            assert len(band)==4
            q,Q,S=map(lambda a:D(str(a)),band[:3])
            u,down,M=(D(v)/x['ticks_per_million']for v in x['caps'][branch])
            assert all(v.is_finite() for v in (q,Q,S)) and 0<q<=Q<S<=M and q<=u and S-Q<=down,('band bounds',index)
            mu=D(A)/N/10**8
            var=(D(B)-D(A)**2/N)/(N-1)/10**16
            assert var>0
            s=S-Q
            if mu:
                b=2*mu/var
                C=(-b*q).exp()-1
                Dd=(-b*S).exp()-(-b*Q).exp()
                denominator=s*C-q*Dd
                delta0=mu*Dd/denominator
                deltaS=mu*C/denominator
                mean=((S**2-Q**2)*C-q*q*Dd)/(2*denominator)-var/(2*mu)
                v=h*mean+mu*((L+ell*s)*C+(K+k*q)*Dd)/denominator
            else:
                den=2*S-s-q
                delta0=var/(q*den);deltaS=var/(s*den)
                mean=(3*S*S-3*S*s+s*s-q*q)/(3*den)
                v=h*mean+((K/q)+k+(L/s)+ell)*var/den
            assert delta0>0 and deltaS>0 and 0<mean<S
            # The generator identity for f(x)=x,x^2 checks both impulse signs
            # and that the recurrence uses q on inflow and Q on withdrawal.
            assert abs(mu+q*delta0-s*deltaS)<=D('1e-24')
            assert abs(var+2*mu*mean+q*q*delta0+(Q*Q-S*S)*deltaS)<=D('1e-24')
            assert abs(v-(h*mean+(K+k*q)*delta0+(L+ell*s)*deltaS))<=D('1e-24')
            if band[-1] is not None:
                supplied=D(str(band[-1]))
                assert supplied.is_finite()and abs(supplied-v)<=D('1e-9'),('cost',index)
            yield v

def evaluate(x,d):
    assert all(b[-1] is not None for b in d['bands'])
    vals=list(compare(x,d))
    return dict(value=None,row_count=len(vals),row_values='decisions.bands[i][3] in THB/day for reviews[i] only',ordering='q,Q,S in millions of THB; no pooled score',optimality_checked=False)

def _check_rows(pid, instance, solution, scratch):
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0523' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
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
        verdict['verified_components'] = [r[3] for r in decisions['bands']]
        verdict['objective_verified'] = True
    return verdict
