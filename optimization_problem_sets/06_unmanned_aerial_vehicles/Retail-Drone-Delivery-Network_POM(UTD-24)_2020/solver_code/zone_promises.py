"""Original P^M with one explicit delivery-time promise per service zone."""
import argparse
import base64
import json
import math
import os
from pathlib import Path
import random
import time
import zlib
import numpy as np


def promise_constants(d):
    M=d["M"]
    if type(M) is not int or M<1:raise ValueError("Invalid service zone count")
    i=np.arange(1,M+1,dtype=float);root=np.sqrt(i)
    A=2*d["lambda"]*d["m"]*np.sum(1/root)/math.sqrt(M)
    B=2*d["lambda"]*d["alpha"]*(2*root.sum()-np.sum(1/root))/M**1.5
    if min(A,B,d["k"])<=0:raise ValueError("Expected positive costs and demand")
    z=A/(5*B);H=4*A/5*(math.pi*z)**.25
    return float(A),float(B),float(z),float(H),i


def promise_pack(point):
    return base64.b64encode(zlib.compress(np.asarray(point,dtype="<f8").tobytes(),6)).decode("ascii")


def promise_unpack(text,N):
    inflater=zlib.decompressobj();raw=inflater.decompress(base64.b64decode(text,validate=True),8*N+1)
    if len(raw)!=8*N or not inflater.eof or inflater.unused_data or inflater.unconsumed_tail:raise ValueError("Invalid delivery-time vector")
    arr=np.frombuffer(raw,dtype="<f8")
    if not np.isfinite(arr).all():raise ValueError("Nonfinite original policy or zone promise")
    return arr


def check_promises(d,candidate):
    try:
        A,B,_,_,i=promise_constants(d);point=promise_unpack(candidate["zone_time_primal"],d["M"]+3)
        n,w,beta=point[:3];tau=point[3:]
        if min(n,w,beta)<0 or n*beta>math.pi+1e-7:raise ValueError("Invalid original service policy")
        if n==0 or beta==0 or w==0:
            delta=np.max(np.abs(tau));profit=-d["k"]*n*n
        else:
            delta=np.max(np.abs(tau-i*(beta/(w*d["M"]))))
            profit=n*(A*math.sqrt(beta*w)-B*math.sqrt(w**5*beta**3))-d["k"]*n*n
        return dict(passed=bool(delta<=1e-7 and abs(profit-candidate["objective"])<=1e-7),zone_count=len(tau),
                    max_original_promise_error=float(delta),objective_recomputed=float(profit))
    except (KeyError,TypeError,ValueError,OverflowError,zlib.error) as exc:return dict(passed=False,errors=[str(exc)])


def build_promises(M,seed):
    rng=random.Random(seed);rate=rng.uniform(.8,2.8);margin=rng.uniform(1.5,4.5);speed=rng.uniform(.8,1.8);n=rng.uniform(3,14)
    beta=math.pi/n
    d={"zone_promise_layout":"original-circular-zones-v1","M":M,"lambda":rate,"m":margin,"alpha":1.,"k":1.,"seed":seed}
    a,b,_,_,_=promise_constants(d)
    d["alpha"]=a/(5*b*speed**2*beta)
    _,_,_,H,_=promise_constants(d);d["k"]=(3*H/8)*n**(-1.25)
    return d


def solve_promises(d,deadline):
    import gurobipy as gp
    from scipy.sparse import coo_matrix
    A,B,z,H,i=promise_constants(d);M=d["M"];k=d["k"]
    n0=(3*H/(8*k))**.8;best=H*n0**.75-k*n0*n0
    # Source dominance first optimizes speed at each coverage and makes n*beta=pi.
    # Any n with a better objective must be in this interval (use the attainable reference profit).
    lo=(.98*best/H)**(4/3);hi=(H/k)**.8
    scale=math.pi**1.5/math.sqrt(z)
    rows=np.arange(M,dtype=np.int32);slope=(i/M)*scale
    mat=coo_matrix((np.r_[-slope,np.ones(M)],(np.tile(rows,2),np.r_[np.full(M,2,dtype=np.int32),rows+3])),shape=(M,M+3)).tocsr()
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",0);env.start()
        with gp.Model("P39_profiled_profit_with_original_zone_delivery_times",env=env) as model:
            model.Params.Threads=2;model.Params.NonConvex=2;model.Params.FeasibilityTol=1e-9
            v=model.addMVar(M+3,lb=np.r_[lo,lo**.75,hi**-1.5,np.zeros(M)],ub=np.r_[hi,hi**.75,lo**-1.5,np.full(M,scale*lo**-1.5)])
            model.addGenConstrPow(v[0].item(),v[1].item(),.75,options="FuncNonlinear=1")
            model.addGenConstrPow(v[0].item(),v[2].item(),-1.5,options="FuncNonlinear=1")
            model.addMConstr(mat,v,"=",np.zeros(M))
            model.setObjective(H*v[1]-k*v[0]*v[0],gp.GRB.MAXIMIZE)
            v.Start=np.r_[n0,n0**.75,n0**-1.5,slope*n0**-1.5]
            model.Params.BestObjStop=best-1e-9;model.Params.TimeLimit=max(.001,deadline-time.monotonic());model.optimize()
            if not model.SolCount:raise ValueError("Original explicit zone-promise problem has no native incumbent")
            raw=v.X;n=raw[0];beta=math.pi/n;omega=math.sqrt(z/beta);obj=n*(A*math.sqrt(beta*omega)-B*math.sqrt(omega**5*beta**3))-k*n*n
            native=dict(variables=model.NumVars,constraints=model.NumConstrs+model.NumGenConstrs,linear_constraints=model.NumConstrs,
                        general_constraints=model.NumGenConstrs,raw_status=model.Status,scope="All M distinct zone promises are native Gurobi columns. Two auxiliary powers replace speed and coverage in the original exact profile.")
            answer=dict(status="optimal" if abs(obj-best)<=1e-7 else "feasible",objective=float(obj),best_bound=float(best),
                zone_time_primal=promise_pack(np.r_[n,omega,beta,raw[3:]]),
                solver_metadata=dict(source_variables=M+3,source_constraints=M+1,reduced_model=native,solver_seconds=model.Runtime))
    if not check_promises(d,answer)["passed"]:raise ValueError("Source zone promises or profit failed")
    return answer


def run_promises():
    p=argparse.ArgumentParser();p.add_argument("--zone-times",action="store_true");p.add_argument("--scale",choices=["large"],default="large")
    p.add_argument("--size",type=int,required=True);p.add_argument("--seed",type=int,required=True);p.add_argument("--time-limit",type=float,default=3600);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
    if not 0<a.time_limit<=3600:raise ValueError("Invalid solve budget")
    end=min(time.monotonic()+a.time_limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    d=build_promises(a.size,a.seed);ans=solve_promises(d,end);ans["validation"]=check_promises(d,ans)
    if time.monotonic()>=end:raise TimeoutError("Total generation/solve budget")
    a.out.mkdir(parents=True,exist_ok=True)
    for name,item in (("instance",d),("solution",ans)):(a.out/(name+".json")).write_text(json.dumps(item,separators=(",",":"),allow_nan=False),encoding="utf8")
