
import math
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

def solve(data):
    if data.get("dispatch_market") == "multi_exposure_v2":
        from driver_menus import solve_competitive
        return solve_competitive(data, data.get("time_limit_seconds", 3600))
    if data.get("single_exposure"):
        from driver_menus import solve_single_exposure
        return solve_single_exposure(data)
    import time as _budget_time
    data=dict(data);data["_constraint_check_deadline"]=_budget_time.monotonic()+3600
    D=unique([d["id"] if isinstance(d,dict) else d for d in data["D"]],"D")
    O=unique([o["id"] if isinstance(o,dict) else o for o in data["O"]],"O")
    a=min(len(D),number(data["a"],"a",1,integer=True))
    b=min(len(O),number(data["b"],"b",1,integer=True))
    if "u_do" not in data or "u_decline" not in data:
        raise ValueError("Core model requires calibrated u_do and positive u_decline; location/fare alone do not determine them")
    u={(d,o):number(data["u_do"][d][o],"u_do",0) for d in D for o in O}
    decline={d:number(data["u_decline"][d],"u_decline",0,strict=True) for d in D}
    model=gp.Model("P0111_menu_matching");model.Params.OutputFlag=0;model.Params.NonConvex=2
    x=model.addVars(D,O,vtype=GRB.BINARY,name="x")
    p=model.addVars(D,O,lb=0,ub=1,name="p")
    z={d:model.addVar(lb=decline[d],ub=decline[d]+sum(u[d,o] for o in O),name=f"Z[{d}]") for d in D}
    for d in D:
        model.addConstr(gp.quicksum(x[d,o] for o in O)<=b,name=f"7[{d}]")
        model.addConstr(z[d]==decline[d]+gp.quicksum(u[d,o]*x[d,o] for o in O))
        for o in O:model.addQConstr(p[d,o]*z[d]==u[d,o]*x[d,o],name=f"prob[{d},{o}]")
    final={}
    for o in O:
        model.addConstr(gp.quicksum(x[d,o] for d in D)<=a,name=f"6[{o}]")
        previous=1
        for i,d in enumerate(D):
            q=model.addVar(lb=0,ub=1,name=f"unselected[{o},{i}]")
            model.addQConstr(q==previous*(1-p[d,o]))
            previous=q
        final[o]=previous
    model.setObjective(gp.quicksum(1-final[o] for o in O),GRB.MAXIMIZE)
    checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
            "objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        menus={d:[o for o in O if x[d,o].X>0.5] for d in D}
        probabilities={d:{o:(u[d,o]/(decline[d]+sum(u[d,j] for j in menus[d])) if o in menus[d] else 0) for o in O} for d in D}
        matched={o:1-math.prod(1-probabilities[d][o] for d in D) for o in O}
        obj=sum(matched.values())
        result.update(menus=menus,selection_probabilities=probabilities,order_match_probabilities=matched)
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<=1e-5}
    result['validation']=getattr(model,'_full_constraint_validation',None)
    result['decision_values']={v.VarName:v.X for v in model.getVars()} if model.SolCount else {}
    return result

if __name__=="__main__":cli(solve)
