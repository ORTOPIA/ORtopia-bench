import datetime,collections,hashlib,json,math,os,random
from fractions import Fraction as F
from pathlib import Path
def hidden(x):
    buf=(Path(os.environ['ORTOPIA_EMPIRICAL_DIR'])/'holdout.json').read_bytes()
    assert hashlib.sha256(buf).hexdigest()==x['holdout_sha256']
    return json.loads(buf)
def laws(x):
    hold=hidden(x);days={d:datetime.date.fromisoformat(d).toordinal()for group in hold.values()for d,_ in group}
    scale=x['ticks_per_unit']
    for index,(store,date,weekday)in enumerate(x['schedule']):
        assert datetime.date.fromisoformat(date).weekday()==weekday
        freq=collections.Counter()
        # Assessment-only population. No counts are used in the order calculation.
        for other,demand in hold[str(store)]:
            dist=abs(days[other]-days[date])
            w=(1+2*int(dist%7==0))*(100-dist)
            assert w>0 and demand>=0
            freq[demand]+=w
        yield index,freq
def sample(x,i,freq):
    # Repeated sampling WITH replacement under the same conditional law.
    t=x['schedule'][i][0];N=len(x['history'][str(t)])
    g=random.Random(x['sample_seed_v14']+i)
    total=sum(freq.values());values=sorted(freq)
    def draw():
        j=g.randrange(total)
        for a in values:
            j-=freq[a]
            if j<0:return a
        raise AssertionError
    return [draw()for _ in range(N)]
def quantile(freq,b,h):
    m=0;mass=sum(freq.values())
    for z in sorted(freq):
        m+=freq[z]
        if (b+h)*m>=b*mass:return z
def cost(freq,b,h,q):
    return sum(w*(b*max(y-q,0)+h*max(q-y,0))for y,w in freq.items())/F(sum(freq.values()))
def evaluate(x,d):
    b,h=x['short'],x['over'];scale=x['ticks_per_unit'];N=len(x['schedule'])
    assert x['scope_v14']=='single_period_conditional_assignment' and b>0 and h>0
    assert set(d)=={'order','assessed'} and len(d['order'])==len(d['assessed'])==len(x['sample_ticks_v14'])==N
    winners=sample_min=zero=0
    for i,freq in laws(x):
        assert sample(x,i,freq)==x['sample_ticks_v14'][i]
        history=collections.Counter(x['sample_ticks_v14'][i])
        q=F(str(d['order'][i]))*scale
        assert q>=0
        a=quantile(freq,b,h);mass=sum(freq.values())
        fl=sum(v for y,v in freq.items()if y<a)
        assert (b+h)*fl<=b*mass<=(b+h)*(fl+freq[a])
        C=cost(freq,b,h,q)/scale;opt=cost(freq,b,h,F(a))/scale
        empirical=cost(history,b,h,q)/scale
        assert C>=opt and d['assessed'][i]==[str(C),str(empirical),str(F(a,scale)),str(opt),str(C-opt),str((C-opt)/opt)if opt else None]
        winners+=C==opt;sample_min+=q==quantile(history,b,h);zero+=opt==0
    return dict(value=None,row_count=N,costs='decisions.assessed[i] = C(q), empirical cost, population optimizer, C*, regret, relative regret (null if denominator zero)',sample_quantile_orders=sample_min,attain_population_optimum=winners,zero_population_costs=zero,optimality_checked=False)

def _check_rows(pid, instance, solution, scratch):
    import os
    os.environ.setdefault("ORTOPIA_EMPIRICAL_DIR", str(instance.parent))
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0535' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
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
        verdict['verified_components'] = [r[0] for r in decisions['assessed']]
        verdict['objective_verified'] = True
    return verdict
