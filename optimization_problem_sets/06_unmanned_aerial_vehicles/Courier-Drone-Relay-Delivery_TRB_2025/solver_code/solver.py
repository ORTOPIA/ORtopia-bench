
import gurobipy as gp
from gurobipy import GRB
from solver_support import CHECKS, cli, number, unique, checked_optimize

def solve(data):
    O=unique(data["orders"],"orders");R=unique(data["couriers"],"couriers");D=unique(data["drones"],"drones")
    P={o:unique(data["pickup_tasks"][o],"pickup_tasks") for o in O}
    L={o:unique(data["delivery_tasks"][o],"delivery_tasks") for o in O}
    AP=sum(P.values(),[]);AL=sum(L.values(),[]);A=AP+AL
    if len(A)!=len(set(A)) or "__start" in A or "__end" in A:raise ValueError("Tasks must have distinct identifiers")
    w={a:number(data["task_time"][a],"task_time",0,strict=True) for a in A}
    l={a:number(data["latest_departure"][a],"latest_departure",0) for a in A};H=max(l.values())
    F=[(a,b) for o in O for a in P[o] for b in L[o]]
    flight={(a,b):number(data["flight"][a][b],"flight",0) for a,b in F}
    model=gp.Model("P0010_complete_arc_M1");model.Params.OutputFlag=0
    beta=model.addVars(A,vtype=GRB.BINARY,name="beta")
    tc=model.addVars(A,lb=0,name="tauC");td=model.addVars(A,lb=0,ub=H,name="tauD")
    end=model.addVars(R,lb=0,name="endC")
    gd={(d,a,b):model.addVar(vtype=GRB.BINARY,name=f"gammaD[{d},{a},{b}]") for d in D for a,b in F}
    gc={};expense=[]
    for o in O:
        model.addConstr(gp.quicksum(beta[a] for a in P[o])<=1)
        model.addConstr(gp.quicksum(beta[a] for a in P[o])==gp.quicksum(beta[b] for b in L[o]))
    for d in D:
        cfg=data["drone"][d];release=number(cfg["release"],"drone.release",0)
        pos={a:number(cfg["reposition"][a],"drone.reposition",0) for a in AP}
        model.addConstr(gp.quicksum(gd[d,a,b] for a,b in F)<=1)
        for a in AP:model.addConstr(td[a]>=(release+pos[a])*gp.quicksum(gd[d,aa,b] for aa,b in F if aa==a))
        travel=gp.quicksum((pos[a]+flight[a,b])*gd[d,a,b] for a,b in F)
        model.addConstr(travel<=number(cfg["travel_budget"],"drone.travel_budget",0))
        expense.append(number(cfg["cost"],"drone.cost",0)*travel)
    for a,b in F:
        active=gp.quicksum(gd[d,a,b] for d in D)
        model.addConstr(active>=beta[a]+beta[b]-1)
        model.addConstr(td[b]>=td[a]+flight[a,b]-(H+flight[a,b])*(1-active))
    for r in R:
        cfg=data["courier"][r];release=number(cfg["release"],"courier.release",0)
        E=[(a,b) for a in ["__start"]+A for b in A+["__end"] if a!=b]
        empty={(a,b):number(cfg["empty_time"][a][b],"empty_time",0) for a,b in E}
        if empty["__start","__end"]!=0:raise ValueError("Idle connection time must be zero")
        for a,b in E:gc[r,a,b]=model.addVar(vtype=GRB.BINARY,name=f"gammaC[{r},{a},{b}]")
        model.addConstr(gp.quicksum(gc[r,"__start",b] for b in A+["__end"])==1)
        model.addConstr(gp.quicksum(gc[r,a,"__end"] for a in ["__start"]+A)==1)
        for a in A:
            out=gp.quicksum(gc[r,a,b] for b in A+["__end"] if b!=a)
            inc=gp.quicksum(gc[r,b,a] for b in ["__start"]+A if b!=a)
            model.addConstr(out==inc);model.addConstr(out<=1)
            t=release+empty["__start",a]
            model.addConstr(tc[a]>=t-t*(1-gc[r,"__start",a]))
        for a,b in E:
            if a=="__start":continue
            target=end[r] if b=="__end" else tc[b]
            model.addConstr(target>=tc[a]+w[a]+empty[a,b]-(l[a]+w[a]+empty[a,b])*(1-gc[r,a,b]))
        travel=gp.quicksum((w.get(a,0)+empty[a,b])*gc[r,a,b] for a,b in E)
        model.addConstr(travel<=number(cfg["travel_budget"],"courier.travel_budget",0))
        expense.append(number(cfg["cost"],"courier.cost",0)*travel)
    for a in A:
        model.addConstr(beta[a]==gp.quicksum(v for (r,aa,b),v in gc.items() if aa==a))
        model.addConstr(tc[a]<=l[a]*beta[a])
        if a in AP:model.addConstr(td[a]>=tc[a]+w[a]*beta[a])
        else:model.addConstr(td[a]<=tc[a])
    revenue=gp.quicksum(number(data["value"][o],"value",0)*beta[a] for o in O for a in P[o])
    model.setObjective(revenue-gp.quicksum(expense),GRB.MAXIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),"objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        result["tasks"]=[{"task":a,"courier_departure":tc[a].X,"drone_time":td[a].X} for a in A if beta[a].X>0.5]
        result["courier_connections"]={r:[[a,b] for (rr,a,b),v in gc.items() if rr==r and v.X>0.5] for r in R}
        result["drone_connections"]={d:[[a,b] for (dd,a,b),v in gd.items() if dd==d and v.X>0.5] for d in D}
        obj=sum(data["value"][o]*beta[a].X for o in O for a in P[o])-sum(t.getValue() for t in expense)
        result["verification"]={"independent_objective":obj,"passed":abs(obj-model.ObjVal)<1e-5}
    if CHECKS and CHECKS[-1].get("has_incumbent"):
        result["validation"] = CHECKS[-1]["full_constraint_validation"]
        result["decision_values"] = CHECKS[-1]["primal_values"]
    return result

if __name__=="__main__":cli(solve)
