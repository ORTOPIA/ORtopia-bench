"""Single-allocation hub location with service-specific inter-hub flows (M1--M8)."""
import argparse
import base64
import json
import math
import os
import random
import time
import zlib
from pathlib import Path

import numpy as np


LAYOUT = "x_ik,z_skl,y_sikl:le-f64-zlib-v1"


def arrays(data):
    origins, hubs, services = (data[key] for key in ("I", "K", "S"))
    if origins != hubs or len(set(origins)) != len(origins) or len(set(services)) != len(services):
        raise ValueError("The large generator indexes every site as a possible hub.")
    def vector(key):
        return np.array([data[key][i] for i in origins], dtype=float)
    def table(mapping):
        return np.array([[mapping[i][j] for j in hubs] for i in origins], dtype=float)
    def tariffs(key):
        return np.array([table(data[key][s]) for s in services])
    distance = table(data["d_kell"])
    return (vector("f_k"), table(data["c_ik"]), table(data["w_ij"]), vector("O_i"),
            vector("Gamma_k"), tariffs("beta^s_kell")*distance,
            tariffs("alpha^s_kell")*distance, tariffs("U^s_kell"))


def slices(n, services):
    assignment = n*n
    tariffs = services*n*n
    width = assignment+tariffs+services*n**3
    return assignment, tariffs, width


def unpack(vector, n, services):
    a, b, width = slices(n, services)
    if vector.size != width:
        raise ValueError("Incorrect number of decision coordinates")
    return vector[:a].reshape(n,n), vector[a:a+b].reshape(services,n,n), vector[a+b:].reshape(services,n,n,n)


def encode(vector):
    return base64.b64encode(zlib.compress(np.asarray(vector,dtype="<f8").tobytes())).decode("ascii")


def decode(text, width):
    decoder = zlib.decompressobj()
    raw = decoder.decompress(base64.b64decode(text,validate=True),8*width+1)
    if len(raw) != 8*width or not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
        raise ValueError("Incorrect hub-vector payload length")
    return np.frombuffer(raw,dtype="<f8")


def check_hub_flow(data, candidate):
    if data.get('freight_region_layout')=='two-candidate-positive-od-v1':return region_check(data,candidate)
    """Recompute every original row and the objective, including diagonal flows."""
    try:
        f, access, demand, outbound, capacity, fixed, variable, limits = arrays(data)
        n = len(f)
        services = len(fixed)
        width = slices(n,services)[2]
        values = decode(candidate["hub_primal"],width)
        x,z,y = unpack(values,n,services)
        if not np.isfinite(values).all() or not math.isfinite(float(candidate["objective"])):
            raise ValueError("Nonfinite decision or objective")
        opened = x.diagonal()
        off = ~np.eye(n,dtype=bool)
        errors = [
            -values.min(), max(x.max(),z.max())-1,
            np.max(np.abs(x-np.rint(x))), np.max(np.abs(z-np.rint(z))),
            np.max(np.abs(x.sum(axis=1)-1)), np.max(x-opened),
            np.max(outbound@x-capacity*opened),
            np.max((opened[:,None]+opened-1-z.sum(axis=0))[off]),
            np.max(np.abs(y.sum(axis=(0,3))-outbound[:,None]*x)),
            np.max(np.abs(y.sum(axis=(0,2))-demand@x)),
            np.max((y.sum(axis=1)-limits*z)[:,off]),
        ]
        objective = float(f@opened + (access*x).sum() + (fixed*z).sum() + np.einsum("skl,sikl->",variable,y))
        error = max(0.0,*errors)
        return dict(passed=bool(error<=1e-5 and abs(objective-float(candidate["objective"]))<=1e-5),
                    complete_for_selected_tex=True, checked=width, max_violation=float(error),
                    recomputed_objective=objective, objective_error=abs(objective-float(candidate["objective"])),
                    method="all hub assignment, tariff, commodity, capacity and domain rows")
    except (ValueError, TypeError, KeyError, OverflowError, zlib.error) as exc:
        return dict(passed=False,complete_for_selected_tex=False,reason=str(exc))


def local_assignment(data):
    f,access,demand,outbound,capacity,fixed,variable,limits = arrays(data)
    n=len(f)
    services=len(fixed)
    value=np.zeros(slices(n,services)[2])
    x,z,y=unpack(value,n,services)
    x[:]=np.eye(n)
    if np.any(outbound>capacity+1e-8) or np.any(limits<demand):
        raise ValueError("Hub capacities or service limits cannot accommodate the local schedule")
    cost=fixed+variable*demand
    best=cost.argmin(axis=0)
    i,j=np.nonzero(~np.eye(n,dtype=bool))
    z[best[i,j],i,j]=1
    y[best[i,j],i,i,j]=demand[i,j]
    # Keeping any pair of self-assigned endpoints entails at least its cheapest lane cost.
    # Closing a hub saves at most its opening and all incident lane costs, each counted once or twice.
    lane=cost.min(axis=0)
    np.fill_diagonal(lane,0)
    lost=f+lane.sum(axis=0)+lane.sum(axis=1)
    if any(np.any(np.delete(access[i],i)<=lost[i]) for i in range(n)):
        raise ValueError("The local assignment optimality certificate does not apply")
    return value,float(f.sum()+lane.sum())


def full_matrix(data):
    from scipy import sparse
    f,access,demand,outbound,capacity,fixed,variable,limits=arrays(data)
    n,services=len(f),len(fixed)
    a,b,width=slices(n,services)
    x,z,y=unpack(np.arange(width,dtype=np.int32),n,services)
    objective=np.r_[(access+np.diag(f)).ravel(),fixed.ravel(),np.broadcast_to(variable[:,None,:,:],y.shape).ravel()]
    ri,ci,coeff=[],[],[]
    rhs,sense=[],[]
    rows=0
    def block(shape,op,right=0):
        nonlocal rows
        count=math.prod(shape)
        ids=np.arange(rows,rows+count,dtype=np.int32).reshape(shape)
        rows+=count
        rhs.append(np.broadcast_to(right,shape).ravel())
        sense.append(np.full(count,op,dtype='S1'))
        return ids
    def add(row,col,val=1):
        row,col,val=np.broadcast_arrays(row,col,val)
        ri.append(row.ravel());ci.append(col.ravel());coeff.append(val.ravel())
    rk=block((n,),'=',1); add(rk[:,None],x)
    rk=block((n,n),'<'); add(rk,x);add(rk,x.diagonal()[None,:],-1)
    rk=block((n,),'<');add(rk[None,:],x,outbound[:,None]);add(rk,x.diagonal(),-capacity)
    k,l=np.nonzero(~np.eye(n,dtype=bool)); lanes=len(k)
    rk=block((lanes,),'>',-1);add(rk[None,:],z[:,k,l]);add(rk,x.diagonal()[k],-1);add(rk,x.diagonal()[l],-1)
    rk=block((n,n),'=');add(rk[None,:,:,None],y);add(rk,x,-outbound[:,None])
    rk=block((n,n),'=');add(rk[None,:,None,:],y);add(rk[:,None,:],x[None,:,:],-demand[:,:,None])
    rk=block((services,lanes),'<');add(rk[:,None,:],y[:,:,k,l]);add(rk,z[:,k,l],-limits[:,k,l])
    matrix=sparse.coo_matrix((np.concatenate(coeff),(np.concatenate(ri),np.concatenate(ci))),shape=(rows,width)).tocsc()
    matrix.eliminate_zeros()
    return matrix,objective,np.concatenate(sense),np.concatenate(rhs),a+b


def solve_hubs(data,deadline):
    import gurobipy as gp
    from gurobipy import GRB
    value,lower=local_assignment(data)
    matrix,obj,sense,rhs,binaries=full_matrix(data)
    types=np.full(len(obj),'C',dtype='S1');types[:binaries]=b'B'
    with gp.Env(params={"OutputFlag":0}) as env, gp.loadModel(env=env,numvars=len(obj),numconstrs=len(rhs),obj=obj,vtype=types,
                      constr_csc=(matrix.data,matrix.indices,matrix.indptr),sense=sense,rhs=rhs) as model:
        model.Params.OutputFlag=0;model.Params.Threads=1
        model.Params.TimeLimit=max(.01,deadline-time.monotonic())
        model.Params.BestObjStop=lower+1e-6
        model.setAttr(GRB.Attr.Start,model.getVars(),value)
        model.optimize()
        if not model.SolCount:
            raise RuntimeError(f"Gurobi returned {model.Status} without a solution")
        optimum=model.ObjVal
        result=dict(status="optimal" if abs(optimum-lower)<=1e-5 else "feasible",objective=optimum,
                    best_bound=lower,hub_primal=encode(model.getAttr(GRB.Attr.X)),solver_metadata=dict(
                    raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                    solver_seconds=model.Runtime),bound_method="opening and all incident lane savings per reassigned site")
    validation=check_hub_flow(data,result)
    if not validation["passed"]:raise ValueError(validation)
    result["validation"]=validation
    return result


def run_hubs(build):
    parser=argparse.ArgumentParser()
    parser.add_argument('--level',choices=['large'],default='large')
    parser.add_argument('--hub-flow',action='store_true')
    parser.add_argument('--size',type=int,required=True)
    parser.add_argument('--seed',type=int,required=True)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--time-limit',type=float,default=3600)
    args=parser.parse_args()
    if args.size<2 or not 0<args.time_limit<=3600:raise ValueError("Invalid size or time limit")
    deadline=min(time.monotonic()+args.time_limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    data=build(None,args.size,random.Random(args.seed))
    data['hub_vector_layout']=LAYOUT
    f,_,w,_,_,fixed,variable,_=arrays(data)
    lane=(fixed+variable*w).min(axis=0);np.fill_diagonal(lane,0)
    savings=f+lane.sum(axis=0)+lane.sum(axis=1)
    for i,site in enumerate(data['I']):
        for hub in data['K']:
            if site!=hub:data['c_ik'][site][hub]+=float(savings[i])
    pilot=solve_hubs(data,deadline)
    x,_,_=unpack(decode(pilot['hub_primal'],slices(args.size,len(data['S']))[2]),args.size,len(data['S']))
    for j,site in enumerate(data['K']):
        load=sum(data['O_i'][i]*x[k,j] for k,i in enumerate(data['I']))
        data['Gamma_k'][site]=max(2*max(data['O_i'].values()),float(load))+1e-8
    # A hub can accept a second origin. The largest resulting OD aggregation
    # has four contributions (two origins and two destinations).
    pair_capacity=4*float(np.max(w))+1e-7
    for service in data['S']:
        for origin in data['K']:
            for dest in data['K']:
                lanes=data['U^s_kell'][service][origin]
                lanes[dest]=max(lanes[dest],pair_capacity)
    result=solve_hubs(data,deadline)
    result['pilot_objective']=pilot['objective']
    args.out.mkdir(parents=True,exist_ok=True)
    for name,record in [('instance',data),('solution',result)]:
        (args.out/(name+'.json')).write_text(json.dumps(record,separators=(',',':'),allow_nan=False),encoding='utf8')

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


