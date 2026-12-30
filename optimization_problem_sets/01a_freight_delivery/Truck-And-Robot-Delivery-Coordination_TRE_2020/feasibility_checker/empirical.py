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
        require(pid=='P0177','wrong model')
        data=instance.read_bytes()
        require(hashlib.sha256(data).hexdigest()=='5bc6c47b651b08f1ec34407f5ce872766f42d4659b11d9c1bd886844a8f219fc','registered instance digest')
        obj=json.loads(data,parse_float=Decimal)
        pkt=json.loads(solution.read_bytes(),parse_float=Decimal)
        require(pkt.get('problem_id',pid)==pid and pkt.get('instance_id','I014')=='I014','instance binding')
        if 'instance_sha256' in pkt:require(pkt['instance_sha256']=='5bc6c47b651b08f1ec34407f5ce872766f42d4659b11d9c1bd886844a8f219fc','wrong candidate input')
        value,detail=evaluate(obj,pkt['decisions'],instance.parent,solution.parent)
        cost=float(value)
        require(math.isfinite(cost),'objective not finite')
        return dict(passed=True,category='verified',value=cost,score_text=str(value),details=detail,optimality_checked=False)
    except FileNotFoundError as e:return dict(passed=None,category='missing_artifact',reason=str(e)[:240])
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError,OverflowError,StopIteration) as e:
        return dict(passed=False,category='invalid_candidate',reason=str(e)[:300] or 'constraint violation')

def evaluate(x,d,images,folder):
    from decimal import localcontext
    nodes=x['nodes'];n=len(nodes);ids=set(range(n));ops=d['operations']
    seen=set();succ={};pred={};visits=[0]*n
    for op in ops:
        a,b,H,R=op['start'],op['end'],op['truck_internal'],op['robot']
        require(all(type(v) is int and v in ids for v in [a,b]+H+R),'node index')
        require(len(R)<=x['robot_capacity_parcels'] and set(H+R).isdisjoint({0,a,b}),'endpoint or capacity')
        require(len(set(H+R))==len(H+R),'duplicate internal customer within an operation')
        require(a not in succ and b not in pred,'in/out degree')
        succ[a]=b;pred[b]=a
        for v in set([a,b]+H+R):visits[v]+=1
    require(0 in pred and succ.keys()==pred.keys(),'balanced boundaries and depot')
    active=set(succ)
    if 'y' in d:
        require(len(d['y'])==n and {i for i,v in enumerate(d['y']) if binary(v)}==active,'y boundary indicators')
    # For each nonempty S containing an active v, a depot path must enter S.
    v=0
    while v not in seen:
        seen.add(v);v=succ[v]
    require(v==0 and active==seen,'connectivity cut')
    require(min(visits)>0,'at least one visit per customer')
    service=F(**x['service_seconds'])
    with localcontext() as ctx:
        ctx.prec=80
        ds=Decimal(service.numerator)/Decimal(service.denominator)
        def travel(path,speed):
            dist=Decimal(0)
            for u,v in zip(path,path[1:]):
                p,q=nodes[u],nodes[v]
                dist+=Decimal((p['x_mm']-q['x_mm'])**2+(p['y_mm']-q['y_mm'])**2).sqrt()
            return 3600*dist/(1000000*Decimal(x[speed]))
        total=Decimal(0)
        for op in ops:
            a,b,H,R=op['start'],op['end'],op['truck_internal'],op['robot']
            truck=travel([a]+H+[b],'truck_kmh')+ds*(len(H)+(b!=0))
            robot=(travel([a]+R+[b],'robot_kmh')+ds*len(R)+Decimal(x['load_seconds'])+Decimal(x['unload_seconds'])) if R else 0
            total+=max(truck,robot)
    return total,dict(nodes=n,boundaries=len(active),operations=len(ops),visits=visits)
