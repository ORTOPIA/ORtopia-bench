"""Optimize the value-exact finite continuous QP for the fixed ten uniform environments."""
import argparse
import hashlib
import json
import time
from fractions import Fraction as F
from pathlib import Path
import gurobipy as gp
from gurobipy import GRB
import math

def need(test,msg):
    if not test:raise ValueError(msg)

def sparse_horizon_model(T, u, b, w, c, k, h0, minG, ell, x):
    """Compile the same two variables and nearest-neighbour inventory row per period."""
    import numpy as np
    import scipy.sparse as sp
    idx = np.arange(T, dtype=np.int32)
    unit = sp.eye(T, format="csc")
    order = sp.diags([1., -1.], [0, -1], shape=(T, T), format="csc")
    A = sp.hstack([-float(b)*unit, order], format="csc")
    # Optimize total profit to keep per-period objective coefficients well scaled.
    constant = float(c*x - T*(c*(u+b)+k+h0+minG))
    linear = np.zeros(2*T)
    linear[:T] = float(u+b+b*c)
    linear[-1] = -float(c)
    lb = np.r_[np.zeros(T), np.full(T, -float(w))]
    ub = np.r_[np.ones(T), np.full(T, float(w))]
    rhs = np.full(T,float(w-u-b))
    rhs[0] = float(x-u-b)
    diagonal = np.r_[np.full(T,-float(b)), np.full(T, -float(ell/(2*w)))]
    coordinates = np.arange(2*T,dtype=np.int32)
    model = gp.loadModel(env=gp.Env(),numvars=2*T,numconstrs=T,modelsense=GRB.MAXIMIZE,
                         objcon=constant,obj=linear,lb=lb,ub=ub,rhs=rhs,
                         sense=np.full(T,b'>',dtype='S1'),
                         constr_csc=(A.data,A.indices,A.indptr),
                         qobj_coo=(diagonal,(coordinates,coordinates)))
    need(model.NumVars==2*T and model.NumConstrs==T and model.NumNZs==3*T-1 and
         model.NumQNZs==2*T and model.ObjCon==constant,"Incorrect horizon model size or objective")
    # Compare native coefficients and bounds against the independently indexed arrays.
    need((model.getA()!=A).nnz==0 and (model.getQ()!=sp.diags(diagonal)).nnz==0,
         "Native constraint matrix or Hessian differs")
    for attribute,expected in (("Obj",linear),("LB",lb),("UB",ub),("RHS",rhs)):
        need(np.array_equal(model.getAttr(attribute),expected),"Native "+attribute+" differs")
    need(all(s==">" for s in model.getAttr("Sense")),"Native row sense differs")
    return model


def hash_file(path):
    with path.open("rb") as stream:
        digest=hashlib.sha256()
        for chunk in iter(lambda: stream.read(1024*1024), b''):
            digest.update(chunk)
        return digest.hexdigest()

def run(inp,out,time_limit,validate):
    start=time.perf_counter();raw=inp.read_bytes();d=json.loads(raw)
    name=d.get("metadata",{}).get("instance_id",inp.stem);digest=hashlib.sha256(raw).hexdigest()

    u,b,w,c,k,h0,ell,x=map(lambda key:F(d[key]),("u","b","w","c","k","h0","ell","x1"))
    T=d["T"];H=(u-w)/2;minG=ell*w/2;zt=-c*w/ell;minJ=minG-c*c*w/(2*ell)
    need(u>3*w>0 and H>=w and abs(x)<=w and min(b,k,h0,c)>0 and ell>=1 and ell>c
         and ell*H-minG>=2*k and (ell-c)*H-minJ>=2*k and u>b*(1-c),"Value-equivalence conditions failed")
    need(type(T) is int and T>=2 and 1>x and 2*(u-w)>1, "Horizon or observable-policy strict-order premise failed")
    if T >= 1000000:
        m = sparse_horizon_model(T, u, b, w, c, k, h0, minG, ell, x)
        scale = T
    else:
        scale = 1
        m=gp.Model("retail_finite_expected_profit")
        p=m.addVars(T,lb=0,ub=1,name="price");z=m.addVars(T,lb=-float(w),ub=float(w),name="offset")
        linp=(u+b+b*c)/T;linz=-c/T;quadp=-b/T;quadz=-ell/(2*w*T)
        constant=c*x/T-c*(u+b)-k-h0-minG
        coefs=(linp,linz,quadp,quadz,constant,w)
        need(all(math.isfinite(float(v)) for v in coefs),"Nonfinite model coefficient")
        m.setObjective(float(constant)+gp.quicksum(float(linp)*p[t]+float(quadp)*p[t]*p[t]+
            float(quadz)*z[t]*z[t] for t in range(T))+float(linz)*z[T-1],GRB.MAXIMIZE)
        rows=[]
        for t in range(T):
            # Maximum beginning stock over the entire preceding uniform support is z_(t-1)+w.
            expr=z[t]-float(b)*p[t];rhs=(x if t==0 else w)-u-b
            if t:expr-=z[t-1]
            rows.append((m.addConstr(expr>=float(rhs),name=f"robust_order_{t}"),rhs))
        m.update()
        for t,(row,rhs) in enumerate(rows):
            lin=m.getRow(row);actual={lin.getVar(j).index:lin.getCoeff(j) for j in range(lin.size())}
            required={p[t].index:-b,z[t].index:1}
            if t:required[z[t-1].index]=-1
            need(actual.keys()==required.keys() and all(actual[k]==float(required[k]) for k in actual) and row.Sense==">" and row.RHS==float(rhs),"Robust inventory row mismatch")
        expr=m.getObjective();q={}
        for j in range(expr.size()):
            a=expr.getVar1(j).index;bidx=expr.getVar2(j).index
            need(a==bidx and a not in q,"Non-diagonal or duplicate native term");q[a]=expr.getCoeff(j)
        need(m.NumVars==2*T and m.NumConstrs==T and m.ModelSense==-1 and m.ObjCon==float(constant) and len(q)==2*T,
             "Native quadratic objective shape changed")
        for t in range(T):
            need(p[t].LB==0 and p[t].UB==1 and p[t].Obj==float(linp) and q[p[t].index]==float(quadp) and
                 z[t].LB==float(-w) and z[t].UB==float(w) and z[t].Obj==float(linz if t==T-1 else 0) and q[z[t].index]==float(quadz),
                 "Native objective coefficient or variable bound changed")
    m.Params.TimeLimit=time_limit;m.Params.Threads=1;m.Params.Method=0
    m.Params.FeasibilityTol=1e-9;m.Params.OptimalityTol=1e-9
    out.parent.mkdir(parents=True,exist_ok=True);lp=out.with_suffix(".lp");m.write(str(lp))
    meta=dict(instance_sha256=digest,columns=m.NumVars,robust_inventory_rows=m.NumConstrs,quadratic_terms=m.NumQNZs,all_coefficients_and_bounds_verified=True,
              lp_sha256=hash_file(lp),gurobi_version=list(gp.gurobi.version()),
              method="Continuous concave QP value-equivalent to the fixed Eq.2 problem, including terminal purchase correction")
    obj=None;v={};status="VALIDATED"
    if not validate:
        m.optimize();status=next((k for k in ("OPTIMAL","INFEASIBLE","INF_OR_UNBD","UNBOUNDED","TIME_LIMIT",
            "INTERRUPTED","NUMERIC","SUBOPTIMAL","SOLUTION_LIMIT") if m.Status==getattr(GRB,k)),str(m.Status))
        meta.update(native_runtime=m.Runtime,sol_count=m.SolCount)
        if m.SolCount:
            obj=m.ObjVal/scale;mu=(1-c)*u-k-h0-minG;val=mu+(c*x+minG-minJ)/T
            if scale != 1:
                values=m.getAttr("X");prices=values[:T];offsets=values[T:]
            else:
                prices=[p[t].X for t in range(T)];offsets=[z[t].X for t in range(T)]
            first_offset=1-u
            first_loss=((first_offset**2+w*w)/(2*w) if abs(first_offset)<=w else abs(first_offset))
            observable=(1-c)*u-k-h0+(c*x-ell*(first_loss+(T-1)*2*w/3))/T
            v=dict(offline_benchmark="pointwise fixed-environment supremum",observable_history_profit=str(observable),
               observable_history_gap_to_pointwise=str(val-observable),policy=dict(price="1",ordinary_target=str(u),terminal_target=str(u+zt),strict_orders=T),
               native_prices=prices,native_offsets=offsets,finite_exact_lower=str(val),finite_exact_upper=str(val),
               stationary_cycle_profit=str(mu),stationary_finite_average=str(mu+c*x/T),
               algorithm_1_regret=None,empty_residual_count=0,initial_inventory_source="supplied_instance",
               finite_policy_role="Eq.2 nonanticipating fixed witness")
    meta.update(native_objective_multiplier=scale,raw_status=m.Status,optimization_calls=0 if validate else 1)
    m.dispose();sol=dict(instance_id=name,status=status,objective_value=obj,variables=v,
        runtime_seconds=time.perf_counter()-start,mip_gap=None,solver_metadata=meta,error=None)
    out.write_bytes((json.dumps(sol,indent=2,allow_nan=False)+"\n").encode())
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--instance",type=Path,required=True);a.add_argument("--output",type=Path,required=True)
    a.add_argument("--time-limit",type=float,required=True);a.add_argument("--validate-only",action="store_true");o=a.parse_args()
    if not 0 < o.time_limit <= 3600:
        a.error("time limit must be positive and at most 3600 seconds")
    run(o.instance,o.output,o.time_limit,o.validate_only)
