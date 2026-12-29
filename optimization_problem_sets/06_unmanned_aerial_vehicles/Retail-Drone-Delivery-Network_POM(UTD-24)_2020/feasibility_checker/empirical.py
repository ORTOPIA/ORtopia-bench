import math
def coefficients(t):
 M=t['M'];l,m,a,k=(t[v]for v in ['lambda','m','alpha','k'])
 assert type(M)==int and M>0 and all(type(u)in (float,int) and u>0 and math.isfinite(u) for u in (l,m,a,k))
 h=math.fsum(1/math.sqrt(i)for i in range(1,M+1));g=math.fsum(math.sqrt(i)for i in range(1,M+1))
 return 2*l*m*h/math.sqrt(M),2*l*a*(2*g-h)/M**1.5,k
def evaluate(x,d):
 rows=x['PM']['markets'];y=d['solutions'];N=len(rows)
 assert len(y)==N==len(x['points'])+1==len(x['profiles'])+1
 peak=0.;active=0;error=0.
 for j,(r,e) in enumerate(zip(rows,y,strict=True)):
  a,b,k=coefficients(r)
  if j:
   A,E,K=x['profiles'][j-1]
   assert math.isclose(a*math.pi,A,rel_tol=1e-12) and math.isclose(b*math.pi**4,E,rel_tol=1e-12) and K==k
  n,w,l,value=e
  assert all(type(u)in (int,float) and math.isfinite(u) for u in e)
  assert n>=0 and w>=0 and l>=0 and n*l<=math.pi+2e-12,'nonnegativity or service arc'
  calc=n*(a*math.sqrt(w*l)-b*w**2*l*math.sqrt(w*l))-k*n*n
  assert math.isclose(calc,value,rel_tol=1e-10,abs_tol=1e-8),'P^M objective'
  if n*l*w>0:
   active+=1
   # Separate evaluation by economic terms: 2 symmetric arcs and M promises.
   width=l/r['M'];gross=travel=0.
   for i in range(1,r['M']+1):
    orders=2*n*r['lambda']*width/math.sqrt(i*width/w)
    gross+=orders*r['m'];travel+=orders*r['alpha']*w*w*(2*i-1)*width
   assert math.isclose(gross-travel-k*n*n,calc,abs_tol=1e-7,rel_tol=1e-10)
  # w^2*l=z. At fixed n>0, profit <= C n^(3/4)-kn^2.
  # G(z)=z^(1/4)(a-bz) maximized at z=a/(5b).
  C=.8*a*(math.pi*a/(5*b))**.25
  ub=5*k/3*(3*C/(8*k))**1.6
  assert value<=ub+1e-7
  error=max(error,abs(ub-value))
  peak=max(peak,n*l)
 return dict(value=None,row_count=N,source_reference=y[0][3],objective_column='solutions[j][3]',active=active,max_full_arc=peak,maximum_absolute_optimum_gap=error,optimality_checked=error<1e-7)

def _check_rows(pid, instance, solution, scratch):
    import hashlib,json,math
    if not __debug__:raise RuntimeError("Assertions must be enabled.")
    raw=instance.read_bytes()
    try:
        packet=json.loads(solution.read_bytes())
        if pid!='P0039' or packet['pid']!=pid or packet['instance_sha256']!=hashlib.sha256(raw).hexdigest():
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
        verdict['verified_components'] = [r[3] for r in decisions['solutions']]
        verdict['objective_verified'] = True
    return verdict
