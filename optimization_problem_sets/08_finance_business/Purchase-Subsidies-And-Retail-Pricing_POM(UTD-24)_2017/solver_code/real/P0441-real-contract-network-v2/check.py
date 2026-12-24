"""Strict standalone checker. Python 3.10+, no third-party dependencies."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
import hashlib, json, math, re, sys
HERE = Path(__file__).resolve().parent
PID = 'P0441'
def require(ok, msg):
    if not ok:
        raise ValueError(msg)
def unique(pairs):
    obj = {}
    for k,v in pairs:
        require(k not in obj,'duplicate JSON field')
        obj[k] = v
    return obj
def badnum(x):
    raise ValueError('invalid numeric token')
number = re.compile(r'-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*|\.[0-9]+)?')
def exact(x):
    if type(x) is int:
        require(abs(x)<=10**24, 'oversized integer')
        return F(x)
    if type(x) is F:
        return x
    require(type(x) is str and len(x)<=64 and number.fullmatch(x), 'expected decimal, integer or rational')
    q = F(x)
    require(q.denominator <= 10**18 and abs(q) <= 10**24,'number outside transport range')
    return q
def parse(b):
    return json.loads(b.decode('utf-8-sig'),object_pairs_hook=unique,parse_float=exact,
                      parse_int=lambda x: exact(int(x)),parse_constant=badnum)
def load():
    data = (HERE/'public'/'instance.json').read_bytes()
    sha = hashlib.sha256(data).hexdigest()
    require(sha==(HERE/'instance.sha256').read_text().strip(), 'modified instance')
    a = json.loads(data,object_pairs_hook=unique,parse_constant=badnum)
    require(a['problem_id']==PID and a['instance_id']==PID+'-real-contract-network-v2', 'wrong instance')
    n = len(a['rows'])
    E = a['edges']
    require(len({tuple(e) for e in E})==len(E) and all(0<=i<j<n for i,j in E), 'invalid graph')
    require({i for e in E for i in e}==set(range(n)), 'isolated contract')
    return a,sha
@lru_cache(maxsize=32000)
def sales_curve(local,pooled,w):
    # Return a single integer denominator per price, and sales numerators by q.
    m = sum(n for _,n in pooled)
    h = sum(n for _,n in local)
    dmax = max(d for d,_ in pooled)
    cnt = [0]*(dmax+1)
    for d,n in pooled:
        cnt[d]+=n*w
    for d,n in local:
        cnt[d]+=n*m
    den = (h+w)*m
    val = [0]
    tail = den
    for n in cnt[:-1]:
        tail -= n
        val.append(val[-1]+tail)
    return den,val
def response(row,prior,w,net,all_lines=False):
    # Maximize exact profit over the complete continuous price/quantity rectangle.
    curves = []
    for p in sorted(prior,key=int):
        den, vals = sales_curve(tuple(map(tuple,row['hist'][p])),tuple(map(tuple,prior[p])),w)
        curves.append((int(p),den,vals))
    dmax = max(len(z[2])-1 for z in curves)
    best = (F(0),-curves[0][0],0)
    picked = (F(0),F(curves[0][0]),0)
    lines = [picked]
    for q in range(1,dmax+1):
        rn,rd,pn,pp,sn,sd = 0,1,curves[0][0],1,0,1
        pl = None
        for price,den,vals in curves:
            y = vals[min(q,len(vals)-1)]
            # Prices are visited in increasing order. Include any interior peak.
            if pl is not None:
                A = price*yl*den-pl*y*dl
                B = yl*den-y*dl
                if B>0 and 2*pl*B<A<2*price*B:
                    diag = 2*(price-pl)*den*dl
                    if A*A*rd>rn*2*B*diag:
                        rn,rd,pn,pp,sn,sd = A*A,2*B*diag,A,2*B,A,diag
            if y*price*rd>rn*den:
                rn,rd,pn,pp,sn,sd = y*price,den,price,1,y,den
            pl,dl,yl = price,den,y
        if all_lines:
            lines.append((F(sn,sd),F(pn,pp),q))
        state = (F(rn,rd)-net*q,-F(pn,pp),-q)
        if state>best:
            best,picked = state,(F(sn,sd),F(pn,pp),q)
    return lines if all_lines else picked

def limits(a):
    return F(a['max_gap']),
def ledger(a,r,x,q):
    c = F(r['c'])
    weight = c*r['median_refill']
    terms = a['pooled_terms']
    z = {('sponsor',0):q*c*x-weight*F(a['budget_fraction'])}
    if r['priority']=='low':
        z['low_floor',r['sku']] = weight*(F(terms['low_floor'])-x)
    if r['priority']=='high':
        z['high_cap',r['sku']] = weight*(x-F(terms['high_cap']))
    return (x,),z
def assess(a,r,x,i):
    x = exact(x)
    require(0<=x<=1,f'subsidy rate {i}')
    prior = a['prior'][str(r['sku'])]
    sold,p,q = response(r,prior,a['prior_weight'],F(r['c'])*(1-x))
    y,z = ledger(a,r,x,q)
    return y,z,sold,dict(positive_orders=int(q>0),interior_prices=int(str(p) not in prior),
                         sponsor_spend=float(q*F(r['c'])*x),sponsor_cap=float(F(r['c'])*r['median_refill']*F(a['budget_fraction'])))
def evaluate(a,rows,E,X):
    # Only upper-level primary variables and a conservative subset of structural rows count.
    from collections import defaultdict
    totals = defaultdict(F)
    counts = Counter()
    metrics,profits = [],[]
    diag = Counter()
    for i,(r,x) in enumerate(zip(rows,X)):
        features,resource,value,info = assess(a,r,x,i)
        for key,amount in resource.items():
            totals[key] += amount
            counts[key] += 1
        metrics.append(features)
        profits.append(float(value))
        diag.update(info)
    gaps = limits(a)
    bound = [0]*len(gaps)
    for i,j in E:
        for k,g in enumerate(gaps):
            d = abs(metrics[i][k]-metrics[j][k])
            require(d<=g,f'link {k} {i} {j}')
            bound[k] += int(d==g)
    active = Counter()
    pools = Counter()
    for key,amount in totals.items():
        if counts[key]<2:
            continue
        require(amount<=0,'pool '+str(key))
        kind = key[0]
        active[kind] += int(amount==0)
        pools[kind] += 1
    return len(rows),len(E)+1,math.fsum(profits),dict(
        summary=dict(diag),binding_links=bound,pool_rows=pools,binding_pools=active,
        distinct_contracts=len({str(x) for x in X}),objective_unit='units')

def verify(a,sha,sol):
    require(type(sol) is dict and set(sol)=={'problem_id','instance_id','instance_sha256','decisions'},'wrong fields')
    require(sol['problem_id']==PID and sol['instance_id']==a['instance_id'] and sol['instance_sha256']==sha,'wrong instance binding')
    decisions = sol['decisions']
    rows, E = a['rows'],a['edges']
    n = len(rows)
    require(type(decisions) is list and len(decisions)==n,'missing or extra decisions')
    variables, constraints, objective, diagnostics = evaluate(a,rows,E,decisions)
    require(math.isfinite(objective), 'nonfinite objective')
    require(variables>10000 and constraints>10000, 'insufficient size')
    return dict(problem_id=PID,instance_id=a['instance_id'],instance_sha256=sha,feasible=True,
                variables=variables,constraints=constraints,objective=float(objective),diagnostics=diagnostics)
def main():
    try:
        require(len(sys.argv)==2,'usage: python check.py solution.json')
        solution = parse(Path(sys.argv[1]).read_bytes())
        out = verify(*load(),solution)
        print(json.dumps(out,allow_nan=False))
    except Exception as e:
        print(json.dumps(dict(feasible=False,error=str(e)[:250]),ensure_ascii=True))
        return 1
    return 0
if __name__=='__main__':
    sys.exit(main())

