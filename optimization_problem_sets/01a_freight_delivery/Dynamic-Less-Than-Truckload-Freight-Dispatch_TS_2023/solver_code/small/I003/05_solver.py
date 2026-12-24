"""Finite DFRP Bellman LP with a rational fixed-point certificate for every state."""
import argparse
from fractions import Fraction as F
import hashlib
import json
from math import lcm
from pathlib import Path
import time
import gurobipy as gp
from gurobipy import GRB
import scoped_core as core


def encode(record):
    return (json.dumps(record,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode()


def construct(data):
    n,T=data["n"],data["T"]
    if type(n) is not int or type(T) is not int or not (3 <= n <= 5 and 2 <= T <= 4):raise ValueError("Unsupported finite benchmark dimensions")
    coords=[(i,d,l) for i in range(n) for d in range(n) if i!=d for l in range(T)]
    index={coord:k for k,coord in enumerate(coords)}
    cap,dist,travel=core.distances(n,T,data["moves"])
    plans=core.read_plans(data,n,T,cap)
    law,release=core.read_laws(data["demand"],n,T,coords,index)
    gamma=core.rational(data["gamma"])
    if not (data["mode"]=="explicit_completion_v1" and 0<gamma<1):raise ValueError("Invalid method or discount")
    params=[core.rational(data[k]) for k in ("beta","c_late","c_out")]
    if min(params)<0:raise ValueError("Negative benchmark economic coefficient")
    tolerance=core.integer(data["p"],1,1000)
    states,actions,mixture=core.close_states(T,coords,index,plans,law,release,travel,dist,tolerance,*params)
    unpack=[]
    for day,inventory in states:
        unpack.append((day,tuple((*coord,x) for coord,x in zip(coords,inventory) if x)))
    root=unpack.index((0,tuple(sorted(map(tuple,data["initial_observed"])))))
    if root not in {k for k,mass in mixture if mass>0}:raise ValueError("S0 is outside day-zero support")
    return unpack,actions,root,gamma


def run(instance,output,time_limit,only=False):
    start=time.perf_counter()
    data=json.loads(instance.read_bytes(),object_pairs_hook=core.unique_keys)
    name=data["metadata"]["instance_id"]
    input_sha=hashlib.sha256(instance.read_bytes()).hexdigest()
    states,actions,root,gamma=construct(data)
    from physical import compile_physical
    catalog, _, _ = compile_physical(data)
    supplied = [[tuple(tuple(q) for q in movement) for movement in daily] for daily in data["plans"]]
    if any(set(day) != set(actual) for day,actual in zip(catalog,supplied)):
        raise ValueError("The daily catalog omits or adds a physically possible dispatch plan")

    model=gp.Model("DFRP_discounted_routing")
    model.ModelSense=GRB.MINIMIZE
    model.Params.Threads=1;model.Params.TimeLimit=time_limit
    model.Params.FeasibilityTol=1e-9;model.Params.OptimalityTol=1e-9
    v=[model.addVar(lb=-GRB.INFINITY,name=f"V_{s}") for s in range(len(states))]
    model.setObjectiveN(v[root],0,priority=2,abstol=0.0,reltol=0.0,name="observed_initial_state")
    model.setObjectiveN(gp.quicksum(v),1,priority=1,abstol=0.0,reltol=0.0,name="all_states")
    rows=[]
    for s,opts in enumerate(actions):
        for plan,reward,trans in opts:
            den=lcm(reward.denominator,*[(gamma*p).denominator for p in trans.values()])
            a={s:den}
            for j,p in trans.items():a[j]=a.get(j,0)-int(den*gamma*p)
            rhs=int(den*reward)
            if any(abs(x)>2**53 for x in (*a.values(),rhs)):raise ValueError("Inexact binary64 row")
            row=model.addConstr(gp.LinExpr(list(a.values()),[v[j] for j in a])>=rhs,name=f"B_{s}_{plan}")
            rows.append((row,a,rhs))
    model.update()
    for oi,prio in ((0,2),(1,1)):
        model.Params.ObjNumber=oi
        if (model.ObjNPriority!=prio or model.ObjNAbsTol!=0 or model.ObjNRelTol!=0 or model.ObjNWeight!=1
             or any(z.ObjN!=int(oi==1 or i==root) for i,z in enumerate(v))):
            raise ArithmeticError("Native objective does not match the fixed S0 and all-state objectives")
    model.Params.ObjNumber=0
    matrix=[]
    for row,coeff,rhs in rows:
        line=model.getRow(row)
        got={line.getVar(i).index:line.getCoeff(i) for i in range(line.size())}
        if got!=coeff or row.Sense!=">" or row.RHS!=rhs:raise ArithmeticError("Native Bellman row differs")
        matrix.append((row.ConstrName,sorted(coeff.items()),rhs))
    output.parent.mkdir(parents=True,exist_ok=True)
    lp=output.with_suffix(".lp")
    model.write(str(lp))
    m=dict(method="Gurobi discounted Bellman LP with exact rational optimal-policy certificate",
           scope="finite service plans with an exact, complete action catalog and stated calendar conventions",gurobi_version=list(gp.gurobi.version()),
           instance_sha256=input_sha,integer_matrix_sha256=hashlib.sha256(encode(matrix)).hexdigest(),
           lp_sha256=hashlib.sha256(lp.read_bytes()).hexdigest(),rows=model.NumConstrs,columns=model.NumVars,
           all_rows_checked=True,both_objectives_checked=True,root_index=root)
    status="VALIDATED";obj=None;variables={}
    if not only:
        model.optimize()
        status=next((k for k in ("OPTIMAL","INFEASIBLE","INF_OR_UNBD","UNBOUNDED","TIME_LIMIT","INTERRUPTED","NUMERIC",
            "SUBOPTIMAL","SOLUTION_LIMIT") if getattr(GRB,k)==model.Status),f"STATUS_{model.Status}")
        m.update(sol_count=model.SolCount,native_runtime=model.Runtime)
        if model.SolCount:
            obj=float(model.ObjVal)
            policy,vals,gaps=core.optimize(actions,gamma)
            if max(abs(F(z.X)-value) for z,value in zip(v,vals))>F(1,10**8) or abs(F(obj)-vals[root])>F(1,10**8):
                raise ArithmeticError("Native and exact rational solutions differ")
            out=[]
            for s,(day,inv) in enumerate(states):
                out.append(dict(day=day,inventory=inv,native_value=v[s].X,exact_value=str(vals[s]),chosen_plan=actions[s][policy[s]][0],
                    options=[dict(plan=k,reward=str(r),successors=[[j,str(prob)] for j,prob in sorted(tr.items())],
                                  slack=str(gap)) for (k,r,tr),gap in zip(actions[s],gaps[s])]))
            variables=dict(observed_initial_index=root,exact_initial_value=str(vals[root]),state_values_and_policy=out)
    m.update(raw_status=model.Status,optimization_calls=0 if only else 1)
    model.dispose()
    output.write_bytes(encode(dict(instance_id=name,status=status,objective_value=obj,variables=variables,
          runtime_seconds=time.perf_counter()-start,mip_gap=None,solver_metadata=m,error=None)))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--instance",type=Path,required=True);p.add_argument("--output",type=Path,required=True)
    p.add_argument("--time-limit",type=float,required=True);p.add_argument("--validate-only",action="store_true")
    a=p.parse_args()
    if not 0 < a.time_limit <= 3600:
        raise ValueError('Expected a positive time limit of at most 3600 seconds')
    run(a.instance, a.output, a.time_limit, a.validate_only)
