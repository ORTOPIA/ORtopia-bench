
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

def solve(data):
    L=unique(data["L"],"L");M=unique(data["M"],"M");V=unique(data["V"],"V")
    groups=data["groups"];G=list(groups)
    I=unique([i for group in groups.values() for i in group],"disjoint grouped areas")
    demand={(i,l):number(data["D"][i][l],"D",0) for i in I for l in L}
    inventory={(m,l):number(data["Q"][m][l],"Q",0) for m in M for l in L}
    wr=number(data["omega_r"],"omega_r",0);wc=number(data["omega_c"],"omega_c",0)
    if abs(wr+wc-1)>1e-9:raise ValueError("weights must sum to one")
    urgency={g:number(data["Omega"][g],"Omega") for g in G}
    den=sum(urgency.values())
    if den==0:raise ValueError("Sum of urgencies must be nonzero")
    volume={l:number(data["UNV"][l],"UNV",0) for l in L}
    cap={m:sum(number(data["UNL"][v],"UNL",0)*number(data["NV"][m][v],"NV",0,integer=True) for v in V) for m in M}
    costs={(m,i,l):number(data["CS"][m][l],"CS")*number(data["u"][i],"elapsed time",0)+number(data["CT"][m][i][l],"CT")
           for m in M for i in I for l in L}
    model=gp.Model("P0310_emergency_allocation");model.Params.OutputFlag=0
    x=model.addVars(M,I,L,lb=0,name="X")
    objective=gp.LinExpr()
    bounds={}
    for g,areas in groups.items():
        total=sum(demand[i,l] for i in areas for l in L)
        if total==0:continue
        lo1,hi1,lo2,hi2=[number(data["normalization"][g][k],k) for k in ("F1_min","F1_max","F2_min","F2_max")]
        if hi1<=lo1 or hi2<=lo2:raise ValueError("Normalization intervals must be positive")
        bounds[g]=(total,lo1,hi1,lo2,hi2)
        F1=gp.quicksum(x[m,i,l] for m in M for i in areas for l in L)/total
        F2=gp.quicksum(costs[m,i,l]*x[m,i,l] for m in M for i in areas for l in L)
        objective+=(urgency[g]/den)*(wr*(F1-lo1)/(hi1-lo1)-wc*(F2-lo2)/(hi2-lo2))
    for i in I:
        for l in L:model.addConstr(gp.quicksum(x[m,i,l] for m in M)<=demand[i,l],name=f"22[{i},{l}]")
    for m in M:
        for l in L:model.addConstr(gp.quicksum(x[m,i,l] for i in I)<=inventory[m,l],name=f"23[{m},{l}]")
        model.addConstr(gp.quicksum(volume[l]*x[m,i,l] for i in I for l in L)<=cap[m],name=f"24[{m}]")
    model.setObjective(objective,GRB.MAXIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
            "objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        result["validation"]=model._full_constraint_validation
        result["variables"]={v.VarName:v.X for v in model.getVars()}
        result["shipments"]={m:{i:{l:x[m,i,l].X for l in L} for i in I} for m in M}
        obj=0
        for g,(total,lo1,hi1,lo2,hi2) in bounds.items():
            f1=sum(x[m,i,l].X for m in M for i in groups[g] for l in L)/total
            f2=sum(costs[m,i,l]*x[m,i,l].X for m in M for i in groups[g] for l in L)
            obj+=urgency[g]/den*(wr*(f1-lo1)/(hi1-lo1)-wc*(f2-lo2)/(hi2-lo2))
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<1e-6}
    if model.SolCount and not result["verification"]["passed"]:raise ValueError("Independent objective check failed")
    return result

if __name__=="__main__":cli(solve)
