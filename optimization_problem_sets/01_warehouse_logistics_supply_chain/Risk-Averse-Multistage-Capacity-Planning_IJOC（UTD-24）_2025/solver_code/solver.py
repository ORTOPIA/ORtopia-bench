"""Solve equation (8), with optional exact aggregation of service tariffs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile
from time import perf_counter

import gurobipy as gp
import numpy as np
from scipy import sparse as sp


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def unpack(data):
    t, m, j = (data[k] for k in ("T","M","N"))
    k = 2**t-1
    tree = data["tree"]
    if tree["parent"] != {str(n):n//2 for n in range(2,k+1)} or tree["leaf_probability"] != {
        str(n):[1,(k+1)//2] for n in range((k+1)//2,k+1)}:
        raise ValueError("Scaled layout requires an equiprobable binary scenario tree")
    def integer_data(raw, shape):
        a = np.asarray(raw)
        if a.shape != shape or not np.issubdtype(a.dtype,np.integer):
            raise ValueError("Invalid shape or noninteger primary data for scaled layout")
        return a.astype(np.int64,copy=False)
    stages = np.array([n.bit_length()-1 for n in range(1,k+1)])
    demand = integer_data(tree["demand"],(k,j))
    c = integer_data(data["period"]["service_cost"],(t,m*j)).reshape(t,m,j)
    f = integer_data(data["period"]["maintenance_cost"],(t,m))
    h = integer_data(data["period"]["unit_capacity"],(t,m))
    if np.min(demand)<0 or np.min(h)<=0 or any(np.array_equal(demand[n],demand[n+1]) for n in range(1,k,2)):
        raise ValueError("Invalid capacities, demand or duplicate sibling histories")
    risk = np.r_[0.,data["risk"]["weight"]]
    alpha = np.r_[0.,data["risk"]["confidence"]]
    if risk.shape!=(t,) or alpha.shape!=(t,) or not (np.all((risk>=0)&(risk<=1)) and
            np.all((alpha[1:]>0)&(alpha[1:]<1))):
        raise ValueError("Invalid risk coefficients")
    return demand,c,f,h,stages,risk,alpha


def original_checks(x,y,eta,u,arrays,objective):
    demand,c,f,h,stage,risk,alpha = arrays
    k = len(stage)
    stock = x.copy()
    for n in range(1,k):
        stock[n] += stock[(n-1)//2]
    costs = (f[stage]*stock).sum(axis=1) + np.array([np.sum(c[t]*y[n]) for n,t in enumerate(stage)])
    p = 0.5**stage
    parent = (np.arange(1,k)-1)//2
    value = sum(p*(1-risk[stage])*costs) + sum(p[:len(eta)]*risk[stage[:len(eta)]+1]*eta)
    value += sum((p*risk[stage]/(1-alpha[stage]))[1:]*u)
    residuals = {"integer_acquisition":float(abs(x-np.rint(x)).max()),
        "domain": max(0.,float(-min(x.min(),y.min(),u.min()))),
        "8b":float(abs(y.sum(axis=1)-demand).max()),
        "8c_resource_units":max(0.,float((y.sum(axis=2)/h[stage]-stock).max())),
        "8d_cost":max(0.,float((costs[1:]-eta[parent]-u).max())),
        "8a_objective":float(abs(value-objective))}
    if not all(np.isfinite(v) and v<=1e-5 for v in residuals.values()):
        raise ValueError(f"Returned solution failed full original rows {residuals}")
    return residuals


def formulate(arrays, aggregate):
    demand,c,f,h,stage,risk,alpha = arrays
    k, j = demand.shape
    t,m,_ = c.shape
    nonleaves = k//2
    min_charge = c.min(axis=1)
    rates = c-min_charge[:,None,:]
    # Each fixed site charge is incurred once per unit of demand in every feasible solution.
    fixed = np.array([min_charge[t] @ demand[n] for n,t in enumerate(stage)])
    if aggregate:
        signatures = rates.transpose(2,0,1).reshape(j,-1)
        _, rep, group = np.unique(signatures,axis=0,return_index=True,return_inverse=True)
        rates = rates[:,:,rep]
        work_d = np.vstack([np.bincount(group,weights=row,minlength=len(rep)) for row in demand])
    else:
        group = None
        work_d = demand
    g = work_d.shape[1]
    mass = 0.5**stage
    base = mass*(1-risk[stage])
    path = np.zeros((k,k))
    for n in range(k):
        path[n,n] = 1
        if n: path[n] += path[(n-1)//2]
    path_facility = sp.kron(path,sp.eye(m),format="csr")
    # Current maintenance rate multiplies all acquisitions on the inclusive path.
    cost_x = sp.block_diag([row.reshape(1,-1) for row in f[stage]],format="csr") @ path_facility
    cost_y = sp.block_diag([sp.csr_matrix(rates[t].reshape(1,-1)) for t in stage],format="csr")
    obj = np.concatenate([np.asarray(base@cost_x).ravel(),np.asarray(base@cost_y).ravel(),
                          mass[:nonleaves]*risk[stage[:nonleaves]+1],
                          (mass*risk[stage]/(1-alpha[stage]))[1:]])
    demand_y = sp.kron(sp.eye(k),sp.hstack([sp.eye(g)]*m),format="csr")
    capacity_y = sp.kron(sp.eye(k*m),np.ones((1,g)),format="csr")
    parent = (np.arange(1,k)-1)//2
    eta_link = sp.csr_matrix((-np.ones(k-1),(np.arange(k-1),parent)),shape=(k-1,nonleaves))
    mat = sp.bmat([[None,demand_y,None,None],
                   [-sp.diags(h[stage].ravel())@path_facility,capacity_y,None,None],
                   [cost_x[1:],cost_y[1:],eta_link,-sp.eye(k-1)]],format="csc")
    mat.eliminate_zeros()
    rhs = np.concatenate([work_d.ravel(),np.zeros(k*m),-fixed[1:]])
    eq = work_d.size
    sense = np.full(len(rhs),b"<",dtype="S1")
    sense[:eq]=b"="
    bounds = np.zeros(len(obj))
    bounds[k*m+k*m*g:k*m+k*m*g+nonleaves]=-gp.GRB.INFINITY
    vtype = np.full(len(obj),b"C",dtype="S1")
    vtype[:k*m]=b"I"
    return dict(numvars=len(obj),numconstrs=len(rhs),objcon=float(base@fixed),obj=obj,lb=bounds,
                vtype=vtype,constr_csc=(mat.data,mat.indices,mat.indptr),sense=sense,rhs=rhs), group,g


def recover_y(demand, group, packed):
    if group is None:
        return packed
    k,m,_ = packed.shape
    y = np.zeros((k,m,demand.shape[1]))
    for g in range(packed.shape[-1]):
        sites = np.flatnonzero(group==g)
        right = np.cumsum(demand[:,sites],axis=1)
        left = right-demand[:,sites]
        before = np.zeros(k)
        for i in range(m):
            end = before+packed[:,i,g]
            y[:,i,sites] = np.maximum(0,np.minimum(end[:,None],right)-np.maximum(before[:,None],left))
            before = end
    return y


def solve(data, input_path, output, mode, time_limit):
    start = perf_counter()
    arrays = unpack(data)
    demand,c,_,_,stage,_,_ = arrays
    k,j = demand.shape
    m = c.shape[1]
    aggregate = mode=="aggregate"
    args, group, g = formulate(arrays,aggregate)
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",0)
        env.start()
        with gp.loadModel(env=env,**args) as model:
            del args
            model.Params.Threads=2
            model.Params.MIPGap=0
            model.Params.MIPGapAbs=0
            model.Params.SoftMemLimit=4
            model.Params.TimeLimit=time_limit
            model.optimize()
            if model.SolCount==0:
                raise RuntimeError(f"Gurobi returned status {model.Status} without an incumbent")
            v = np.asarray(model.getAttr("X"))
            objective,bound = model.ObjVal, model.ObjBound
            meta = {"variables":model.NumVars,"rows":model.NumConstrs,"nonzeros":int(model.DNumNZs),
                    "raw_status":model.Status,"gurobi_seconds":model.Runtime,"mip_gap":model.MIPGap}
    cut = k*m
    x = v[:cut].reshape(k,m)
    packed = v[cut:cut*(g+1)].reshape(k,m,g)
    cut *= g+1
    eta = v[cut:cut+k//2]
    u = v[cut+k//2:]
    y = recover_y(demand,group,packed)
    check = original_checks(x,y,eta,u,arrays,objective)
    output.parent.mkdir(parents=True,exist_ok=True)
    point_path = output.with_suffix(".npz")
    with NamedTemporaryFile("wb",dir=output.parent,delete=False) as f:
        np.savez_compressed(f,x=x,y=y,eta=eta,u=u)
        tmp = Path(f.name)
    os.replace(tmp,point_path)
    result = {"instance_id":data["metadata"]["instance_id"],"status":"OPTIMAL" if meta["raw_status"]==2 else "FEASIBLE",
              "objective_value":objective,"best_bound":bound,"original_variables":k*(m+m*j)+k//2+k-1,
              "original_constraints":k*(j+m)+k-1,"actual_backend":meta,"aggregation_used":aggregate,
              "returned_original_policy":point_path.name,"point_sha256":sha(point_path),
              "instance_sha256":sha(input_path),"original_residuals":check,"wall_seconds":perf_counter()-start}
    with NamedTemporaryFile("w",encoding="utf-8",dir=output.parent,delete=False) as f:
        json.dump(result,f,indent=2,allow_nan=False)
        tmp = Path(f.name)
    os.replace(tmp,output)
    print(result["instance_id"],result["status"],objective,meta["gurobi_seconds"],flush=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--instance","--instance-file",type=Path,required=True)
    cli.add_argument("--output",type=Path,required=True)
    cli.add_argument("--mode",choices=["full","aggregate"],default="full")
    cli.add_argument("--time-limit",type=float,default=3600)
    args=cli.parse_args()
    data=json.loads(args.instance.read_bytes())
    if data.get("metadata",{}).get("layout")!="scaled-8":
        sys.exit(subprocess.call([sys.executable,str(Path(__file__).with_name("reference_solver.py")),
                                  "--instance",str(args.instance),"--output",str(args.output),
                                  "--time-limit",str(args.time_limit)]))
    solve(data,args.instance,args.output,args.mode,args.time_limit)
