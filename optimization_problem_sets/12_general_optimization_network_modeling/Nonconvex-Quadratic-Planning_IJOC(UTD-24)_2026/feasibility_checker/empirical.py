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
        require(pid=='P0197','wrong model')
        data=instance.read_bytes()
        require(hashlib.sha256(data).hexdigest()=='f5b594c5f4bcdc6fc955b046cf27c1faea9fb9d40fadc6c46637fc37238e4c04','registered instance digest')
        obj=json.loads(data,parse_float=Decimal)
        pkt=json.loads(solution.read_bytes(),parse_float=Decimal)
        require(pkt.get('problem_id',pid)==pid and pkt.get('instance_id','I013')=='I013','instance binding')
        if 'instance_sha256' in pkt:require(pkt['instance_sha256']=='f5b594c5f4bcdc6fc955b046cf27c1faea9fb9d40fadc6c46637fc37238e4c04','wrong candidate input')
        value,detail=evaluate(obj,pkt['decisions'],instance.parent,solution.parent)
        cost=float(value)
        require(math.isfinite(cost),'objective not finite')
        return dict(passed=True,category='verified',value=cost,score_text=str(value),details=detail,optimality_checked=False)
    except FileNotFoundError as e:return dict(passed=None,category='missing_artifact',reason=str(e)[:240])
    except (AssertionError,ValueError,TypeError,KeyError,IndexError,ArithmeticError,AttributeError,OverflowError,StopIteration) as e:
        return dict(passed=False,category='invalid_candidate',reason=str(e)[:300] or 'constraint violation')

import gzip
def evaluate(x,d,images,folder):
    n=x['vertices'];m=x['edges'];deg=x['degrees']
    require(set(d)<={'x','segment','W','t','instance_id','status','objective','cut','volume','modularity_fraction','optimality_proven','valid_lower_bound','pair_count','corner_rule','seed'},'unsupported fields; use x, segment, W and t')
    require(x['quadratic_indices']==n and x['bilinear_terms']==n*(n-1)//2 and x['breakpoints']==['0','1/2','1'] and x['objective_linear']==[-4*m*int(i in set(x['self_loop_indices'])) for i in range(n)],'different QCQP')
    require(len(d['x'])==n,'x cardinality')
    z=list(map(real,d['x']))
    Y=d.get('segment',[int(2*y>1) for y in z])
    require(len(Y)==n,'one interval per vertex')
    # For interval [s/2,(s+1)/2] the marginal weights must be (1-a,a).
    A=[2*y-binary(s) for y,s in zip(z,Y)]
    require(all(0<=q<=1 for q in A),'x not in selected interval')
    graph=(images/x['source_file']).read_bytes()
    if hashlib.sha256(graph).hexdigest()!=x['source_sha256']:raise FileNotFoundError('expected registered graph')
    index={v:j for j,v in enumerate(x['vertex_ids'])}
    edges=set()
    for ln in gzip.decompress(graph).splitlines():
        if not ln or ln.startswith(b'#'):continue
        i,j=map(int,ln.split())
        edges.add(tuple(sorted((index[i],index[j]))))
    dg=[0]*n
    for i,j in edges:dg[i]+=1;dg[j]+=1
    require(len(edges)==m and dg==deg and sorted(i for i,j in edges if i==j)==x['self_loop_indices'],'graph mismatch')
    volume=sum(y*k for y,k in zip(z,dg))
    # Q=kk^T-2mA excluding loops. Loops are linear -4m*x_i, as recorded. Start at the feasible
    # product lift and apply every supplied coordinate, with no sparsity cap.
    value=volume**2-4*m*sum(z[i]*z[j] for i,j in edges if i!=j)+sum(a*y for a,y in zip(x['objective_linear'],z))
    seen=set()
    for kind in ('W','t'):
        for i,j,w0 in d.get(kind,[]):
            require(type(i)is int and type(j)is int and 0<=i<=j<n and (i,j) not in seen,'unique upper triangle indices')
            seen.add((i,j))
            w=real(w0);v=z[i]*z[j]
            if i==j:
                require(kind=='W' and v<=w<=v+A[i]*(1-A[i])/4,'diagonal cone/secant')
                value+=(dg[i]*dg[i])*(w-v)
            else:
                # Four possibly nonzero entries: (1-ai-aj+t, ai-t, aj-t, t).
                # These are necessary and sufficient given the two marginals.
                t=w if kind=='t' else A[i]*A[j]+4*(w-v)
                require(max(0,A[i]+A[j]-1)<=t<=min(A[i],A[j]),'pair Lambda nonnegative')
                value+=(2*dg[i]*dg[j]-4*m*int((i,j) in edges))*(t-A[i]*A[j])/4
    if 'objective' in d:require(real(d['objective'])==value,'objective mismatch')
    return value,dict(vertices=n,pairs=n*(n-1)//2,independent_entries=len(seen),nonbinary=sum(0<y<1 for y in z),registered_rows=x['explicit_linear_rows'])
