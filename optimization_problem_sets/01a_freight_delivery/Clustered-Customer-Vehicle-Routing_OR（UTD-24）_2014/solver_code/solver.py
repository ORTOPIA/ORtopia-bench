
from decimal import Decimal, ROUND_CEILING
import itertools
import math
import time
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize, CHECKS

def solve(data):
    if "cluster_coordinates" in data:
        from cluster_pairing import solve_cluster_pairs
        return solve_cluster_pairs(data)
    V=unique(data["V"],"V");depot=str(data["depot"])
    if depot not in V:raise ValueError("Unknown depot")
    groups={str(k):list(map(str,v)) for k,v in data["clusters"].items()}
    allc=unique([i for C in groups.values() for i in C],"partition")
    if set(allc)!=set(V)-{depot}:raise ValueError("Clusters must partition all customers")
    Q=number(data["Q"],"Q",0,strict=True);m=number(data["m"],"m",1,integer=True)
    demand={i:number(data["d"][i],"d",0,strict=True) for i in allc}
    owner={i:C for C,g in groups.items() for i in g}
    cd={C:sum(demand[i] for i in g) for C,g in groups.items()}
    if any(d>Q for d in cd.values()):return {"status":"Infeasible","objective_value":None,"reason":"Cluster demand exceeds capacity"}
    edges=list(itertools.combinations(V,2))
    def c(i,j):return number(data["c"][i][j],"c",0)
    for i,j in edges:
        if abs(c(i,j)-c(j,i))>1e-9:raise ValueError("c must be symmetric")
    costs={};internal_paths={}
    deadline=time.monotonic()+3600
    for i,j in edges:
        if i!=depot and j!=depot and owner[i]==owner[j]:
            middle=[v for v in groups[owner[i]] if v not in (i,j)]
            best=math.inf;bestpath=None
            for perm in itertools.permutations(middle):
                if time.monotonic()>deadline:raise ValueError("Exact Hamilton-path preprocessing timed out; no approximate coefficients used")
                route=(i,)+perm+(j,);value=sum(c(a,b) for a,b in zip(route,route[1:]))
                if value<best:best=value;bestpath=route
            costs[i,j]=best;internal_paths[i,j]=bestpath
        else:costs[i,j]=c(i,j)
    model=gp.Model("P0048_CluVRP2");model.Params.OutputFlag=0
    x={}
    for i,j in edges:
        if (i,j) in internal_paths:x[i,j]=model.addVar(lb=0,name=f"x[{i},{j}]")
        else:
            other=j if i==depot else i
            upper=2 if depot in (i,j) and len(groups[owner[other]])==1 else 1
            x[i,j]=model.addVar(lb=0,ub=upper,vtype=GRB.INTEGER,name=f"x[{i},{j}]")
    def cut(S):return gp.quicksum(x[i,j] for i,j in edges if (i in S)!=(j in S))
    for C,g in groups.items():
        S=set(g);model.addConstr(cut(S)==2,name=f"10[{C}]")
        if len(g)>1:
            for v in g:
                inside=gp.quicksum(x[i,j] for i,j in edges if v in (i,j) and i in S and j in S)
                outside=gp.quicksum(x[i,j] for i,j in edges if v in (i,j) and ((i in S)!=(j in S)))
                model.addConstr(inside==outside,name=f"9[{v}]")
    model.addConstr(cut({depot})==2*m,name="11")
    names=list(groups);cuts=0
    for size in range(1,len(names)+1):
        for subset in itertools.combinations(names,size):
            S=set(i for C in subset for i in groups[C])
            model.addConstr(cut(S)>=2*int((sum(Decimal(str(data["d"][i])) for C in subset for i in groups[C])/Decimal(str(data["Q"]))).to_integral_value(rounding=ROUND_CEILING)),name=f"12[{cuts}]");cuts+=1
    model.setObjective(gp.quicksum(costs[e]*x[e] for e in edges),GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
        "objective_value":model.ObjVal if model.SolCount else None,"all_capacity_cut_count":cuts}
    if model.SolCount:
        selected=[{"edge":e,"value":x[e].X,"unit_cost":costs[e],"internal_path":internal_paths.get(e)} for e in edges if x[e].X>1e-7]
        obj=sum(e["value"]*e["unit_cost"] for e in selected)
        result["selected_edges"]=selected
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<1e-5}
    result["validation"] = CHECKS[-1]["full_constraint_validation"] if CHECKS else {"passed":False,"reason":"no_validated_incumbent"}
    result["decision_values"] = CHECKS[-1].get("primal_values",{}) if CHECKS else {}
    return result

if __name__=="__main__":cli(solve)
