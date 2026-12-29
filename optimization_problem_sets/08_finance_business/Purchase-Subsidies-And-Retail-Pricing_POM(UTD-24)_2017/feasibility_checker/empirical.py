"""Original FP problem, continuous prices interpolating adjacent histograms and smallest-response ties."""
from fractions import Fraction as F
from functools import lru_cache
@lru_cache(maxsize=32000)
def sales_curve(local, pooled, w):
    m = sum((n for _, n in pooled))
    h = sum((n for _, n in local))
    dmax = max((d for d, _ in pooled))
    cnt = [0] * (dmax + 1)
    for d, n in pooled:
        cnt[d] += n * w
    for d, n in local:
        cnt[d] += n * m
    den = (h + w) * m
    val = [0]
    tail = den
    for n in cnt[:-1]:
        tail -= n
        val.append(val[-1] + tail)
    return (den, val)

def response(row, prior, w, net, all_lines=False):
    curves = []
    for p in sorted(prior, key=int):
        den, vals = sales_curve(tuple(map(tuple, row['hist'][p])), tuple(map(tuple, prior[p])), w)
        curves.append((int(p), den, vals))
    dmax = max((len(z[2]) - 1 for z in curves))
    best = (F(0), -curves[0][0], 0)
    picked = (F(0), F(curves[0][0]), 0)
    lines = [picked]
    for q in range(1, dmax + 1):
        rn, rd, pn, pp, sn, sd = (0, 1, curves[0][0], 1, 0, 1)
        pl = None
        for price, den, vals in curves:
            y = vals[min(q, len(vals) - 1)]
            if pl is not None:
                A = price * yl * den - pl * y * dl
                B = yl * den - y * dl
                if B > 0 and 2 * pl * B < A < 2 * price * B:
                    diag = 2 * (price - pl) * den * dl
                    if A * A * rd > rn * 2 * B * diag:
                        rn, rd, pn, pp, sn, sd = (A * A, 2 * B * diag, A, 2 * B, A, diag)
            if y * price * rd > rn * den:
                rn, rd, pn, pp, sn, sd = (y * price, den, price, 1, y, den)
            pl, dl, yl = (price, den, y)
        if all_lines:
            lines.append((F(sn, sd), F(pn, pp), q))
        state = (F(rn, rd) - net * q, -F(pn, pp), -q)
        if state > best:
            best, picked = (state, (F(sn, sd), F(pn, pp), q))
    return lines if all_lines else picked
def parameters(x,r):
    c=F(r['c']);assert 0<c<=min(map(int,r['hist']))
    prior=x['prior'][str(r['sku'])];w=F(x['fp_pseudoweight'])
    assert set(prior)==set(r['hist']) and w>0
    # The historical local counts are supplemented by W observations with
    # pooled frequencies. Multiplying both components by a common denominator
    # leaves every conditional probability unchanged.
    assert w.denominator==1
    return c,response(r,prior,int(w),c,True)
def best(lines,net):
    return max(lines,key=lambda z:(z[0]*z[1]-net*z[2],-z[1],-z[2]))
def optimize(c,lines,b):
    # Firm optimal profit is the upper envelope of affine lines in subsidy.
    # Keep isolated multiway crossings because ties break by price and then q.
    hull=[]
    for y,p,q in lines:
        a=p*y-c*q
        while hull:
            u,v,l=hull[-1];start=(v-a)/(q-u)
            if l is None or start>=l:break
            hull.pop()
        hull.append((q,a,start if hull else None))
    options=[]
    for i,(q,a,left) in enumerate(hull):
        L=max(F(0),left or F(0))
        U=min(c,hull[i+1][2] if i+1<len(hull) else c,b/q if q else c)
        if U<L:continue
        r=(L+U)/2
        if L==U and best(lines,c-r)[2]!=q:continue
        y,p,_=lines[q];options.append((y,-r,-p,-q))
    y,nr,np,nq=max(options)
    return -nr,-np,-nq,y
def evaluate(x,d):
    assert x['problem_id']=='P0441' and set(d)=={'contracts','certify'} and type(d['certify']) is bool
    assert type(d['contracts']) is list and len(d['contracts'])==len(x['rows'])==len(x['fp_budget_cents'])>0
    count=0;interior=0
    for i,(r,item,v) in enumerate(zip(x['rows'],d['contracts'],x['fp_budget_cents'])):
        assert type(item) is list and len(item)==4
        sub,p,q,sales=map(F,item);b=F(v)
        assert min(b,sub,q,sales)>=0 and sub*q<=b,('sponsor budget',i)
        c,lines=parameters(x,r)
        if sub>c:raise ValueError('unbounded firm objective, no best response above full subsidy')
        assert (sales,p,q)==best(lines,c-sub),('not smallest profit-maximizing response',i)
        if d['certify']:assert sales==optimize(c,lines,b)[3],('greater attainable consumption',i)
        count+=sub>0
        interior+=str(p) not in r['hist']
    return dict(value=None,row_count=len(x['rows']),positive_subsidies=count,non_grid_prices=interior,objective_column='contracts[i][3] = expected consumption',optimality_checked=d['certify'])

def _check_rows(pid, instance, solution, scratch):
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0441' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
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
        verdict['verified_components'] = [r[3] for r in decisions['contracts']]
        verdict['objective_verified'] = True
    return verdict
