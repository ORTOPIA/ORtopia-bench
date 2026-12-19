"""Explicit G_j and F_ji deadline expressions in the original single-market model (14)."""
import argparse
import base64
import json
import math
import os
from pathlib import Path
import time
import zlib
import numpy as np


def service_coefficients(data):
    n=data["N"];T=data["tau_m"];q=data["q"];m=data["m"]
    if m!=n*T or min(n,q,T)<1:raise ValueError("Batch shape")
    ma=np.asarray(data["mu_i_a"]);sa=np.asarray(data["sigma_i_a"])
    ms=np.asarray(data["mu_i_s"]).reshape(m,q);ss=np.asarray(data["sigma_i_s"]).reshape(m,q)
    speed=np.asarray(data["v_j"]);g=np.asarray([data["j_i"][str(j+1)] for j in range(n)])-1
    if (ma.shape!=(m*q,) or sa.shape!=ma.shape or speed.shape!=(m,) or
        g.shape!=(n,T) or np.any(np.sort(g.ravel())!=np.arange(m)) or
        np.any(np.sort(g//n,axis=1)!=np.arange(T)) or any(data["a_j"][str(j+1)]!=j//n for j in range(n,m))):
        raise ValueError("Source index sets")
    costs=data["beta"]*math.sqrt(q+1)/speed
    v=ms.sum(axis=1);sq=(ss**2).sum(axis=1);gs=data["gamma_s"];ga=data["gamma_a"]
    C=float((costs.sum()+v.sum()+gs*np.sqrt(np.sum(sq[g],axis=1)).sum())/(m*q))
    R=float((v.sum()+costs.sum())/(n*ma.sum()))
    K=float((sum(data["mu_k_top_N"])+data["gamma_k"]*math.sqrt(n)*data["sigma_k"])/n)
    A=[ma.reshape(m,q)[:,1:].sum(axis=1)+ga*np.sqrt((sa.reshape(m,q)[:,1:]**2).sum(axis=1))]
    B=[v+gs*np.sqrt(sq)+costs]
    def cumulative(x):return np.concatenate((np.zeros((1,n)),np.cumsum(x.reshape(T,n),axis=0)),axis=0)
    service=cumulative(v+costs);variances=cumulative(sq)
    arrivals=np.r_[0.,np.cumsum(ma)];arrival_variance=np.r_[0.,np.cumsum(sa*sa)]
    for lag in range(1,T):
        j=np.arange(lag*n,m)
        lower=(j+1-lag*n)*q;upper=j*q+1
        A.append(-(arrivals[upper]-arrivals[lower])+ga*np.sqrt(np.maximum(0,arrival_variance[upper]-arrival_variance[lower])))
        B.append(((service[lag+1:]-service[:T-lag])+gs*np.sqrt(np.maximum(0,variances[lag+1:]-variances[:T-lag]))).ravel())
    return C,R,K,np.concatenate(A),np.concatenate(B)


def build_service_batches(t,seed):
    rng=np.random.default_rng(seed);n=2;q=3;m=t*n
    d=dict(batch_service_layout="source-deadlines-le64-v1",q=q,N=n,tau_m=t,m=m,beta=float(rng.uniform(.35,.65)),
         gamma_a=float(rng.uniform(.15,.45)),gamma_s=float(rng.uniform(.2,.48)),gamma_k=float(rng.uniform(.18,.38)),
         sigma_k=float(rng.uniform(.08,.13)),c_T=float(rng.uniform(2.2,4.7)),v_j=rng.uniform(1.5,2.6,m).tolist(),
         mu_i_s=rng.uniform(.9,1.1,m*q).tolist(),sigma_i_s=rng.uniform(.03,.09,m*q).tolist(),
         mu_k_top_N=rng.uniform(.45,.85,n).tolist(),a_j={str(j+1):j//n for j in range(n,m)},seed=seed)
    allocation=np.array([rng.permutation(n)+r*n+1 for r in range(t)])
    d["j_i"]={str(j+1):allocation[:,j].tolist() for j in range(n)}
    service=sum(d["mu_i_s"])+sum(d["beta"]*math.sqrt(q+1)/u for u in d["v_j"])
    ma=rng.uniform(.94,1.06,m*q)*service/(n*m*q)
    d["mu_i_a"]=ma.tolist();d["sigma_i_a"]=(ma*rng.uniform(.06,.18,m*q)).tolist()
    C,R,K,A,B=service_coefficients(d);lo,hi=.60,.80
    d["epsilon"]=1-R*hi
    # Both ends of the planned interval are certified when a service coefficient is negative.
    d["alpha"]=float(np.maximum(A/lo+B,A/hi+B).max())+.01
    if not 0<d["epsilon"]<1:raise ValueError("Utilization calibration")
    return d


def pack_service(values):
    return base64.b64encode(zlib.compress(np.asarray(values,dtype="<f8").tobytes(),6)).decode("ascii")


def unpack_service(text,n):
    z=zlib.decompressobj();raw=z.decompress(base64.b64decode(text,validate=True),8*n+1)
    if len(raw)!=8*n or not z.eof or z.unused_data or z.unconsumed_tail:raise ValueError("Service-time vector length")
    v=np.frombuffer(raw,dtype="<f8")
    if not np.isfinite(v).all():raise ValueError("Nonfinite deadline variable")
    return v


def check_batch_service(data,answer):
    try:
        C,R,K,A,B=service_coefficients(data)
        packed=unpack_service(answer["batch_service_primal"],2+len(A));p,w=packed[:2];z=packed[2:]
        if not(0<p<=1 and w>0):raise ValueError("Original policy domain")
        err=max(0.,float(np.max(np.abs(z-(A/p+B)))),float(np.max(z-data["alpha"])),R*p-1+data["epsilon"],K-R*p*w)
        val=C*p*w+(1-p)*data["c_T"]
        return dict(passed=bool(err<=1e-7 and abs(val-answer["objective"])<=1e-7),max_violation=float(err),
                    P=float(p),w=float(w),objective_recomputed=float(val),checked_G=data["m"],checked_F=len(A)-data["m"])
    except (KeyError,TypeError,ValueError,OverflowError,zlib.error) as exc:return dict(passed=False,errors=[str(exc)])


def solve_batch_service(d,end):
    import gurobipy as gp
    from scipy.sparse import coo_matrix
    C,R,K,A,B=service_coefficients(d);s=len(A);indices=np.arange(s,dtype=np.int32)
    # Column ordering is x=1/P, w, all G, then all F by increasing lag and batch number.
    matrix=coo_matrix((np.r_[-A,np.ones(s)],(np.tile(indices,2),np.r_[np.zeros(s,dtype=np.int32),indices+2])),
                      shape=(s,s+2)).tocsr()
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",0);env.start()
        with gp.Model("source_P0004_explicit_batch_deadlines",env=env) as model:
            model.Params.Threads=2;model.Params.FeasibilityTol=1e-9
            v=model.addMVar(s+2,lb=np.r_[1.,0.,np.full(s,-gp.GRB.INFINITY)],ub=np.r_[gp.GRB.INFINITY,gp.GRB.INFINITY,np.full(s,d["alpha"])])
            model.addMConstr(matrix,v,"=",B)
            model.addConstr((1-d["epsilon"])*v[0]>=R);model.addConstr(v[1]>=K/R*v[0])
            # With K,C,c_T>0 the smallest admissible w at every x is Kx/R.
            # The original objective then strictly increases in x. Minimizing w has exactly the same optimizers.
            model.setObjective(v[1],gp.GRB.MINIMIZE);model.Params.TimeLimit=max(.001,end-time.monotonic());model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError("Explicit deadline LP status "+str(model.Status))
            point=v.X;point[0]=1/point[0];p,w=point[:2];obj=float(C*p*w+(1-p)*d["c_T"])
            native=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,
                        primary_decisions=2,batch_service_variables=s,deadline_upper_bounds=s,
                        scope="Full presolve-input LP. Each G and F is a separate column with one defining equality and its original deadline as an upper bound.")
            assert native["variables"]==s+2
            result=dict(status="optimal",objective=obj,best_bound=float(C*K/R+(1-(1-d["epsilon"])/R)*d["c_T"]),
                batch_service_primal=pack_service(point),solver_metadata=dict(source_variables=s+2,source_constraints=model.NumConstrs,
                    reduced_model=native,solver_seconds=model.Runtime,raw_status=model.Status))
    if abs(result["best_bound"]-obj)>1e-7:raise ValueError("Scalar participation and utilization bound")
    return result


def run_batch_service():
    parser=argparse.ArgumentParser();parser.add_argument("--batch-service",action="store_true");parser.add_argument("--scale",choices=["large"],default="large")
    parser.add_argument("--size",type=int,required=True);parser.add_argument("--time-limit",type=float,default=3600);parser.add_argument("--seed",type=int,required=True);parser.add_argument("--out",type=Path,required=True)
    a=parser.parse_args()
    if not 0<a.time_limit<=3600:raise ValueError("Invalid solve budget")
    end=min(time.monotonic()+a.time_limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    d=build_service_batches(a.size,a.seed);out=solve_batch_service(d,end);out["validation"]=check_batch_service(d,out)
    if not out["validation"]["passed"] or time.monotonic()>=end:raise ValueError(out["validation"])
    a.out.mkdir(parents=True,exist_ok=True)
    for name,res in (("instance",d),("solution",out)):
        (a.out/(name+".json")).write_text(json.dumps(res,separators=(",",":"),allow_nan=False),encoding="utf8")
