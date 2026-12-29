import math

def evaluate(x,d):
    assert set(d)=={'fixed_price','quantity_ray','theorem_test','economic','proportional'} and d['quantity_ray']=='q=-t, t>0'
    assert d['theorem_test']=='z fixed, r=p-z, p tends to infinity'
    P=d['fixed_price']
    assert type(P) in (int,float) and math.isfinite(P) and P<=0
    rows=x['markets']
    assert len(rows)==len(d['economic']) and sum(v[6]for v in rows)==x['target']
    high_r=high_p=bad=0;least=math.inf
    for i,(row,reply)in enumerate(zip(rows,d['economic'])):
        n=row[6];c,b,m,a=row[-4:]
        assert c>0 and n>0 and m>a>0 and b>a/c
        # Fixed P<=0 and q=-t imply P min(q,D)-c q >= (c-P)t.
        # This holds at every r and for every shock. The response problem
        # has no finite optimum on the literal unconstrained real domain.
        least=min(least,c-P)
        # Geometric contradiction in the global theorem: uniform density
        # is positive; at fixed z, nonnegative subsidy permits arbitrarily
        # large p-c. Positive curvature anywhere defeats (9). A concave
        # strictly decreasing y cannot be positive on an unbounded domain.
        assert 2*a*c*c>0 and (m-a)**2>4*a*m
        # Economic illustration, not the certified original. One real
        # nonnegative firm quantity, no price or subsidy cap. Extend the
        # decreasing linear demand smoothly and positively after y=a.
        r,p,q,s,spend,profit=reply
        assert all(type(z) in (float,int)and math.isfinite(z)for z in reply)
        assert r>0 and p>c and q>0 and s>0 and p-r<c+(m-a)/b
        y=m+b*(r+c-p)
        assert y>=a and abs(y-a*(c/p)**2-b*(p-c))<1e-9
        assert abs(q-n*(y+a-2*a*c/p))<1e-8
        assert abs(s-n*(y-a*(c/p)**2))<1e-8 and abs(s-n)<1e-8
        assert abs(spend-r*s)<1e-5 and abs(profit-(p*s-c*q))<1e-5 and profit>0
        assert 0<(m-a)/(2*b)<(m-a)/b
        # For A=m+br, (A-a)^2>4aA holds and grows for all r>=0.
        # A strictly decreasing derivative on the linear part and the
        # strict upper bound aA/b beyond it prove global best response.
        high_r+=r>x['domain']['rebate'][1];high_p+=p>x['domain']['price'][1]
        bad+=m>=1
    # A second construction meets y(c)<Gamma market by market and preserves the total target.
    assert len(d['proportional'])==len(rows)
    factor=x['target']/math.fsum(v[6]*v[-2]for v in rows)
    assert factor>1 and abs(math.fsum(q[3]for q in d['proportional'])-x['target'])<1e-8
    for row,reply in zip(rows,d['proportional'],strict=True):
        n=row[6];c,b,m,a=row[-4:];goal=m*factor
        r,p,q,s,spend,profit=reply
        assert all(type(z)in(float,int)and math.isfinite(z)for z in reply)
        assert r>0 and p>c and q>0 and s>n*m and p-r<c+(m-a)/b
        y=m+b*(r+c-p)
        assert y>a and abs(y-a*(c/p)**2-b*(p-c))<1e-9
        assert abs(q-n*(y+a-2*a*c/p))<1e-8
        assert abs(s-n*(y-a*(c/p)**2))<1e-8 and abs(s-n*goal)<1e-8
        assert abs(spend-r*s)<1e-5 and abs(profit-(p*s-c*q))<1e-5 and profit>0
        assert -2*b+2*a*c*c/p**3<0
    assert least>0
    return dict(value=None,row_count=len(rows),unbounded_supplier_rows=len(rows),minimum_linear_gain=least,illustration_only=True,economic_rows=len(rows),fails_yc_target=bad,above_old_subsidy_limit=high_r,above_old_price_limit=high_p,no_government_score=True,allocation_ratio=factor,conditional_target_strict=len(rows),conditional_target_total=x['target'])

def check(pid, instance, solution, scratch):
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0473' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
            raise ValueError("Wrong instance or candidate digest")
        if packet['scope']!='blocked':raise ValueError('Wrong model scope')
        r=evaluate(json.loads(raw),packet['decisions'])
        assert isinstance(r,dict) and 'value'in r
        if r['value'] is not None:assert math.isfinite(float(r['value']))
        if 'blocked'=='batch':assert r['value'] is None and int(r['row_count'])>0
        json.dumps(r,allow_nan=False)
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError) as exc:
        return {'passed':False,'category':'invalid_candidate','reason':str(exc)[:320]or 'Invalid original-model submission'}
    r=dict(r)
    if 'blocked'=='blocked':
        assert r['value'] is None
        r.update(passed=False,category='certified_conflict',certificate_checked=True,optimality_checked=False,scope='model inconsistency certificate')
    else:
        r.update(passed=True,category='verified',scope='blocked')
        r.setdefault('optimality_checked',False)
    return r
