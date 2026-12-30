"""Original-domain verifier. This file is self-contained for the registered instance."""
from pathlib import Path
import json,math,hashlib
from decimal import Decimal
from fractions import Fraction as F
def require(c, reason):
    if not c:raise ValueError(reason)
def real(v):
    require(type(v) in (int,float,Decimal,str,F),'expected a finite decimal or rational')
    return F(str(v))
def binary(v):
    require(type(v) is int and v in (0,1),'binary domain')
    return v
def check(pid,instance,solution,scratch):
    if not __debug__:return {'passed':None,'category':'check_error','reason':'Python assertions disabled'}
    try:
        instance=Path(instance);solution=Path(solution)
        require(pid=='P0030','wrong model')
        data=instance.read_bytes()
        require(hashlib.sha256(data).hexdigest()=='d89c7eb07673dbc33cffaab2b63c5752b5f402afa61e731d095649d9faabf9bf','registered instance digest')
        obj=json.loads(data,parse_float=Decimal)
        pkt=json.loads(solution.read_bytes(),parse_float=Decimal)
        require(pkt.get('problem_id',pid)==pid and pkt.get('instance_id','P0030-Iowa-Production-Dispatch')=='P0030-Iowa-Production-Dispatch','instance binding')
        if 'instance_sha256' in pkt:require(pkt['instance_sha256']=='d89c7eb07673dbc33cffaab2b63c5752b5f402afa61e731d095649d9faabf9bf','wrong candidate input')
        value,detail=evaluate(obj,pkt['decisions'],instance.parent,solution.parent)
        cost=float(value)
        require(math.isfinite(cost),'objective not finite')
        return dict(passed=True,category='verified',value=cost,score_text=str(value),details=detail,optimality_checked=False)
    except FileNotFoundError as e:return dict(passed=None,category='missing_artifact',reason=str(e)[:240])
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError,OverflowError,StopIteration) as e:
        return dict(passed=False,category='invalid_candidate',reason=str(e)[:300] or 'constraint violation')

def evaluate(x,d,images,folder):
    n=len(x['areas']);T=x['periods'];K=x['vehicles'];N=len(x['demand'])
    assert n==8 and T==K==2 and N==26
    plan=d['plan'];sc=d['scenarios']
    if isinstance(plan,dict):plan=plan['weeks']
    require(len(plan)==T and len(sc)==N,'stage sizes')
    fixed=F(0);visits=[];setup=[]
    for a in plan:
        y=binary(a['setup']);setup.append(y)
        fixed+=y*x['setup_cost']
        routes=a.get('routes',a.get('vehicles'))
        require(len(routes)==K,'vehicle count')
        groups=[]
        for path in routes:
            if isinstance(path,dict):path=path['route_node_indices']
            require(isinstance(path,list) and len(path)>=2 and path[0]==path[-1]==0,'route endpoints')
            inner=path[1:-1]
            require(all(type(j) is int and 0<j<n for j in inner) and len(inner)==len(set(inner)),'simple depot cycle')
            group=set(inner)
            if groups:
                prev=groups[-1]
                require(not(group & prev) and (bool(prev) or not group),'customer uniqueness and vehicle order')
                # The binary prefix inequalities coincide with lexicographic order on the visit vectors.
                require(tuple(i in prev for i in range(1,n))>=tuple(i in group for i in range(1,n)),'prefix order')
            groups.append(group)
            for i,j in zip(path,path[1:]):
                if i!=j:fixed+=x['travel'][min(i,j)][max(i,j)]
        visits.append(groups)
    def vector(z,start):
        if isinstance(z,dict):
            z=z.get('quantities',z)
            z=[z[j] for j in x['areas'][start:]]
        require(len(z)==n-start,'recourse vector length')
        vals=list(map(real,z))
        require(min(vals)>=0,'nonnegative recourse')
        return [F(0)]*start+vals
    totals=F(0);count=0
    for w,dd in enumerate(x['demand']):
        weeks=sc[w]['weeks'] if isinstance(sc[w],dict) else sc[w]
        require(len(weeks)==T,'recourse horizon')
        last=x['initial']
        for t,a in enumerate(weeks):
            need=[0]+dd[t];future=[0]+[sum(line[j-1] for line in dd[t:]) for j in range(1,n)]
            p=real(a['production']);stock=vector(a['inventory'],0);short=vector(a['shortage'],1)
            rows=[vector(v,1) for v in a['delivered']]
            require(len(rows)==K and 0<=p<=min(x['C'],sum(future))*setup[t],'production activation')
            for k,v in enumerate(rows):
                require(sum(v)<=x['Q']*bool(visits[t][k]),'vehicle capacity')
                for j in range(1,n):
                    require(v[j]<=min(x['Q'],x['L'][j],future[j])*(j in visits[t][k]),'delivery visit')
            for j in range(n):
                require(stock[j]+need[j]<=x['L'][j],'storage')
                delta=(sum(r[j] for r in rows)+short[j]) if j else p-sum(map(sum,rows))
                require(last[j]+delta==stock[j]+need[j],'exact balance')
            totals+=p*x['production_cost']+sum(a*b for a,b in zip(x['holding'],stock))+sum(a*b for a,b in zip(x['shortage'],short[1:]))
            count+=sum(v.denominator!=1 for v in [p,*stock,*short,*sum(rows,[])])
            last=stock
    require(real(x['probability'])*N==1,'scenario probabilities')
    return fixed+totals/N,dict(scenarios=N,periods=T,customers=n-1,vehicles=K,nonintegral=count)
