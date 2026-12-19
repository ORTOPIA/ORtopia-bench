"""Source M1–M11 with many freight origins and two candidate hubs contained in I."""
import argparse
import base64
import itertools
import json
import math
import os
from pathlib import Path
import random
import time
import zlib
import numpy as np


def region_instance(n,seed):
    if type(n) is not int or n<4:raise ValueError("Use at least four shipping sites")
    rng=random.Random(seed)
    w0=[rng.randint(1,5) for _ in range(19)];w1=[rng.randint(1,5) for _ in range(23)]
    data=dict(freight_region_layout="two-candidate-positive-od-v1",hub_vector_layout="x_ik,z_skl,y_sikl:le-f64-zlib-v1",
              origin_count=n,K=[0,1],S=["rail","road"],od_to_west_period=w0,od_to_east_period=w1,
              home_access_cost=[rng.randint(1,4) for _ in range(13)],cross_access_surcharge=[rng.randint(32,42) for _ in range(17)],
              f_k=[rng.randint(13,23) for _ in range(2)],d_kell=[[0,1],[1,0]],
              alpha=[[[1,rng.randint(1,2)],[rng.randint(1,2),1]],[[1,rng.randint(3,4)],[rng.randint(3,4),1]]],
              beta=[[[0,rng.randint(16,25)],[rng.randint(16,25),0]],[[0,rng.randint(2,7)],[rng.randint(2,7),0]]],
              origin_index="I consists of the numbered freight origins 0 through origin_count-1. The candidates 0 and 1 also receive freight. The ordinary local candidate is i modulo 2.",
              od_rule="w[i,0] and w[i,1] read the respective periods at index i; set w[i,i]=0 at i=0 and 1. All remaining OD values are zero. O_i is the row sum.",
              access_rule="The local assignment c_ik costs the periodic home access amount. Add the periodic cross access surcharge when k differs from i modulo 2.")
    ids,w,o,home,_,_,_=region_arrays(data,check_limits=False)
    loads=np.bincount(home,weights=o,minlength=2).astype(np.int64);cap=1+int(o.max())
    data['Gamma_k']=[int(o.sum()),int(loads[1])+cap]
    lane=[int(w[home==k,1-k].sum())+cap for k in (0,1)]
    data['U']=[[[0,lane[0]],[lane[1],0]],[[0,lane[0]],[lane[1],0]]]
    return data


def region_arrays(d,check_limits=True):
    n=d['origin_count']
    if type(n) is not int or n<4 or d.get('freight_region_layout')!='two-candidate-positive-od-v1' or d['K']!=[0,1] or d['S']!=['rail','road']:
        raise ValueError('Invalid hub or origin indexing')
    ix=np.arange(n,dtype=np.int32);home=ix%2
    def period(k):
        a=d[k]
        if not isinstance(a,list) or not a or any(type(v) is not int or v<=0 for v in a):raise ValueError('Invalid '+k)
        return np.asarray(a,np.int32)[ix%len(a)]
    w=np.column_stack((period('od_to_west_period'),period('od_to_east_period')));w[0,0]=w[1,1]=0
    access=period('home_access_cost')[:,None]+(np.arange(2)!=home[:,None])*period('cross_access_surcharge')[:,None]
    fixed=np.asarray(d['beta'])*np.asarray(d['d_kell']);var=np.asarray(d['alpha'])*np.asarray(d['d_kell'])
    if fixed.shape!=(2,2,2) or var.shape!=(2,2,2) or np.min(var)<0 or np.min(fixed)<0:raise ValueError('Invalid service economics')
    if check_limits and (np.shape(d['U'])!=(2,2,2) or np.shape(d['Gamma_k'])!=(2,) or min(d['Gamma_k'])<=0):raise ValueError('Invalid fleet or activation capacities')
    return ix,w,w.sum(axis=1),home,access,fixed,var


def region_split(v,n):
    if v.size!=10*n+8:raise ValueError("Provide every original x, z and y coordinate")
    return v[:2*n].reshape(n,2),v[2*n:2*n+8].reshape(2,2,2),v[2*n+8:].reshape(2,n,2,2)


def region_encode(v):
    return base64.b64encode(zlib.compress(np.asarray(v,dtype="<f8").tobytes())).decode('ascii')


def region_decode(s,n):
    dec=zlib.decompressobj();width=(10*n+8)*8
    raw=dec.decompress(base64.b64decode(s,validate=True),width+1)
    if len(raw)!=width or not dec.eof or dec.unused_data or dec.unconsumed_tail:raise ValueError('Invalid complete freight vector')
    return np.frombuffer(raw,dtype='<f8')


def region_check(data,candidate):
    try:
        ix,w,o,home,access,fixed,var=region_arrays(data);n=len(ix);v=region_decode(candidate['hub_primal'],n);x,z,y=region_split(v,n)
        if not np.isfinite(v).all():raise ValueError('Nonfinite physical decision')
        obj=candidate.get('objective',candidate.get('objective_value'))
        if type(obj) not in (float,int) or not math.isfinite(obj):raise ValueError('Finite objective required')
        opened=x[:2].diagonal();diag=np.eye(2,dtype=bool);off=~diag
        residual=dict(M2=float(np.max(np.abs(x.sum(1)-1))),M3=float(np.max(x-opened,initial=0)),
            M4=float(np.max(o@x-np.asarray(data['Gamma_k'])*opened,initial=0)),
            M5=float(np.max((opened[:,None]+opened-1-z.sum(axis=0))[off],initial=0)),
            M6=float(np.max(np.abs(y.sum(axis=(0,3))-o[:,None]*x))),
            M7=float(np.max(np.abs(y.sum(axis=(0,2))-(w[:,0,None]*x[0]+w[:,1,None]*x[1])))),
            M8=float(np.max((y.sum(axis=1)-np.asarray(data['U'])*z)[:,off],initial=0)),
            domains=float(max(0,-v.min(),x.max()-1,z.max()-1,np.max(np.abs(x-np.rint(x))),np.max(np.abs(z-np.rint(z))))))
        physical=float(np.dot(data['f_k'],opened)+np.sum(x*access)+np.sum(z*fixed)+np.einsum('skl,sikl->',var,y))
        residual['objective']=abs(physical-obj);errors=[s for s,t in residual.items() if t>1.e-5]
        return dict(passed=not errors,errors=errors,residuals=residual,objective_recomputed=physical,
                    variables=10*n+8,constraints=7*n+8,interhub_adjustable_choices=4*(n-2),
                    method='Original M1-M11 including diagonal flows, individual origin/receiver equalities, hub opening and service capacity')
    except (ValueError,TypeError,KeyError,OverflowError,zlib.error) as exc:return dict(passed=False,errors=[str(exc)])


def region_certificate(data):
    """An original shipment lower bound for each opening/service pattern."""
    ix,w,o,home,access,fixed,var=region_arrays(data);n=len(ix);U=np.asarray(data['U'])
    candidates=[]
    for openings in ((0,),(1,),(0,1)):
        if sum(data['Gamma_k'][q] for q in openings)<int(o.sum()):continue
        deals=itertools.product((1,2,3),repeat=2) if len(openings)==2 else [(0,0)]
        for masks in deals:
            z=np.zeros((2,2,2),np.uint8)
            for k,mask in enumerate(masks):
                for s in (0,1):z[s,k,1-k]=bool(mask&(1<<s))
            allowed=z.astype(bool);allowed[:,0,0]=True;allowed[:,1,1]=True
            tariffs=np.where(allowed,var,np.inf);best_service=tariffs.argmin(axis=0);rate=tariffs.min(axis=0)
            if len(openings)==1:
                loc=openings[0];assign=np.full(n,loc,np.int32)
                cost=access[:,loc]+o*rate[loc,loc];demand=np.zeros_like(w);demand[:,loc]=o
            else:
                demand=w;eligible=access+w[:,0,None]*rate[:,0]+w[:,1,None]*rate[:,1]
                assign=eligible.argmin(axis=1);assign[:2]=(0,1);cost=eligible[ix,assign]
            lower=float(sum(data['f_k'][k] for k in openings)+np.sum(fixed*z)+cost.sum())
            loads=np.bincount(assign,weights=o,minlength=2)
            ok=all(loads[k]<=data['Gamma_k'][k] for k in openings)
            for k in openings:
                s=best_service[k,1-k];ok=ok and demand[assign==k,1-k].sum()<=U[s,k,1-k]*z[s,k,1-k]
            candidates.append((lower,ok,openings,masks))
    lower=min(q[0] for q in candidates)
    attaining=[q for q in candidates if q[1] and q[0]==lower]
    if not attaining:raise ValueError('The pattern lower bound requires a physically feasible attaining assignment')
    _,_,opens,masks=attaining[0]
    v=np.zeros(10*n+8);x,z,y=region_split(v,n)
    for k,m in enumerate(masks):
        for s in (0,1):z[s,k,1-k]=bool(m&(1<<s))
    allowed=z.astype(bool);allowed[:,0,0]=True;allowed[:,1,1]=True
    tariff=np.where(allowed,var,np.inf);rate=tariff.min(0);service=tariff.argmin(0)
    if len(opens)==1:
        assign=np.full(n,opens[0],np.int32);demand=np.zeros_like(w);demand[:,opens[0]]=o
    else:
        assign=(access+w[:,0,None]*rate[:,0]+w[:,1,None]*rate[:,1]).argmin(axis=1);assign[:2]=(0,1);demand=w
    x[ix,assign]=1
    for l in (0,1):y[service[assign,l],ix,assign,l]=demand[:,l]
    return lower,v,dict(eligible_opening_and_service_patterns=len(candidates),attaining_open_hubs=list(opens),attaining_offdiagonal_service_masks=list(masks))


def region_matrix(data):
    from scipy import sparse
    i,w,o,home,access,fixed,var=region_arrays(data);n=len(i);kk=np.arange(2,dtype=np.int32);ss,src=np.indices((2,2),dtype=np.int32)
    width=10*n+8;rows=7*n+8;x,z,y=region_split(np.arange(width,dtype=np.int32),n);opened=x[:2].diagonal()
    r2=i;r3=n+x;r4=3*n+kk;r5=3*n+2+kk;r6=3*n+4+x;r7=5*n+4+x;r8=7*n+4+2*ss+src
    rr=[];cc=[];vv=[]
    def add(row,col,coef=1):
        a,b,c=np.broadcast_arrays(row,col,coef);rr.append(a.astype(np.int32,copy=False).ravel());cc.append(b.astype(np.int32,copy=False).ravel());vv.append(c.astype(float,copy=False).ravel())
    add(r2[:,None],x);add(r3,x);add(r3,opened[None,:],-1)
    add(r4[None,:],x,o[:,None]);add(r4,opened,-np.asarray(data['Gamma_k']))
    add(r5[None,:],z[:,kk,1-kk]);add(r5,opened,-1);add(r5,opened[1-kk],-1)
    add(r6[None,:,:,None],y);add(r6,x,-o[:,None])
    add(r7[None,:,None,:],y)
    for j in (0,1):add(r7,x[j],-w[:,j,None])
    for k in (0,1):
        add(r8[:,k,None],y[:,:,k,1-k]);add(r8[:,k],z[:,k,1-k],-np.asarray(data['U'])[:,k,1-k])
    matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(rows,width)).tocsc();matrix.eliminate_zeros()
    obj=np.empty(width);a,b,c=region_split(obj,n);a[:]=access;a[kk,kk]+=data['f_k'];b[:]=fixed;c[:]=var[:,None,:,:]
    rhs=np.zeros(rows);rhs[r2]=1;rhs[r5]=-1
    sense=np.full(rows,b'<');sense[r2]=b'=';sense[r5]=b'>';sense[3*n+4:7*n+4]=b'='
    types=np.full(width,b'C');types[:2*n+8]=b'B'
    return matrix,obj,rhs,sense,types


def solve_region(data,limit=3600):
    import gurobipy as gp
    start=time.monotonic();end=min(start+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    bound,initial,proof=region_certificate(data);matrix,obj,rhs,sense,types=region_matrix(data)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):
            env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG']);env.setParam('OutputFlag',1);env.setParam('LogToConsole',0)
        env.start()
        with gp.loadModel(env=env,numvars=matrix.shape[1],numconstrs=matrix.shape[0],obj=obj,vtype=types,sense=sense,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix,obj,rhs,types
            model.setAttr('Start',initial);del initial
            model.Params.TimeLimit=max(.01,end-time.monotonic()-2);model.Params.BestObjStop=bound+1e-7;model.optimize()
            if not model.SolCount:raise RuntimeError('Gurobi returned no original hub-flow incumbent')
            value=model.ObjVal;packed=region_encode(model.getAttr('X'))
            meta=dict(raw_status=model.Status,solver_seconds=model.Runtime,native_best_bound=model.ObjBound,native_mip_gap=model.MIPGap,
                      actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs,matrix_nonzeros=model.NumNZs))
    sol=dict(status='optimal' if abs(value-bound)<1e-6 else 'feasible_not_proven_optimal',objective=value,best_bound=bound,
             mip_gap=(value-bound)/max(1,abs(value)),hub_primal=packed,solver_metadata=meta,certificate=proof,
             bound_method='Enumerate the two candidate openings and the enabled off-diagonal services. For each pattern minimize every original shipment and access charge with capacities relaxed, then verify the attaining joint assignment and service flows against all capacities.')
    sol['validation']=region_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol


def run_regional_freight():
    parser=argparse.ArgumentParser()
    parser.add_argument('--level',choices=['large'],default='large');parser.add_argument('--hub-flow',action='store_true');parser.add_argument('--regional-hubs',action='store_true')
    parser.add_argument('--size',type=int,default=250002);parser.add_argument('--seed',type=int,default=20260631)
    parser.add_argument('--out',type=Path,required=True);parser.add_argument('--time-limit',type=float,default=3600)
    args=parser.parse_args()
    if not 0<args.time_limit<=3600:parser.error('Use a budget in (0,3600]')
    if args.out.exists():raise FileExistsError('Choose a fresh output directory')
    data=region_instance(args.size,args.seed);sol=solve_region(data,args.time_limit)
    args.out.mkdir(parents=True)
    for f,d in [('instance',data),('solution',sol)]:(args.out/(f+'.json')).write_text(json.dumps(d,separators=(',',':'),allow_nan=False),encoding='utf8')
