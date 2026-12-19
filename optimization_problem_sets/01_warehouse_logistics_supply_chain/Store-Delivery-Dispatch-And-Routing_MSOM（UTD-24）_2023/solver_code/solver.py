
import time
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize, CHECKS

def solve(data):
    if "dispatch_horizon" in data:
        from dispatch_horizon import solve_dispatch_grid
        return solve_dispatch_grid(data)
    customers=unique(data["customers"],"customers",False);depot=str(data["depot"])
    if depot in customers:raise ValueError("Depot must not be a customer")
    n=number(data["n"],"n",1,integer=True);N=number(data["N"],"N",n,integer=True)
    K=number(data["K"],"K",0,integer=True);Q=number(data["Q"],"Q",0,strict=True)
    L=number(data["L_max"],"L_max",0);service=number(data["service_time"],"service_time",0)
    periods=list(range(n+1,N+1));nodes=[depot]+customers
    travel={(i,j):number(data["travel"][i][j],"travel",0) for i in nodes for j in nodes if i!=j}
    demand={i:number(data["demand"][i],"demand",1,integer=True) for i in customers}
    times={p:number(data["period_times"][str(p)],"period_times") for p in range(n,N+1)}
    if any(times[p]<=times[p-1] for p in periods):raise ValueError("Period times must increase")
    occupied={p:number(data["occupied"][str(p)],"occupied",0,integer=True) for p in range(n,N+1)}
    routes=[];deadline=time.monotonic()+3600
    def extend(path,load,arrival,total):
        if time.monotonic()>deadline:raise ValueError("Complete route enumeration timed out")
        if path:
            duration=arrival+service+travel[path[-1],depot]
            routes.append({"customers":path,"cost":total,"duration":duration})
        last=path[-1] if path else depot
        for i in customers:
            if i in path or load+demand[i]>Q:continue
            a=arrival+(service if path else 0)+travel[last,i]
            if a<=L:extend(path+[i],load+demand[i],a,total+a)
    extend([],0,0,0)
    model=gp.Model("P0067_full_F1");model.Params.OutputFlag=0
    theta=model.addVars(range(len(routes)),vtype=GRB.BINARY,name="theta")
    x=model.addVars(periods,range(K+1),vtype=GRB.BINARY,name="x")
    z=model.addVars(periods,range(K+1),vtype=GRB.BINARY,name="z")
    objective=gp.quicksum(r["cost"]*theta[j] for j,r in enumerate(routes))
    for p in periods:
        for k in range(K+1):
            cost=data["future_cost"][str(p)][str(k)]
            if cost is None:x[p,k].UB=0
            else:objective+=number(cost,"future_cost")*x[p,k]
        model.addConstr(gp.quicksum(x[p,k] for k in range(K+1))==1,name=f"16[{p}]")
        model.addConstr(gp.quicksum(z[p,k] for k in range(K+1))==1,name=f"17[{p}]")
        current=gp.quicksum(theta[j] for j,r in enumerate(routes) if r["duration"]>times[p]-times[n])
        model.addConstr(current<=gp.quicksum(k*z[p,k] for k in range(K+1)),name=f"18[{p}]")
        future=gp.LinExpr()
        for m in range(n+1,p+1):
            for k in range(K+1):
                omega=number(data["omega"][str(m)][str(p)][str(k)],"omega",0)
                if (m==p and omega!=k) or (k==0 and omega!=0):raise ValueError("omega_m^m(k)=k and omega_m^p(0)=0 required")
                future+=omega*x[m,k]
        model.addConstr(future<=K-occupied[p]-gp.quicksum(k*z[p,k] for k in range(K+1)),name=f"15[{p}]")
    model.addConstr(theta.sum()<=K-occupied[n],name="19")
    for i in customers:model.addConstr(gp.quicksum(theta[j] for j,r in enumerate(routes) if i in r["customers"])==1,name=f"20[{i}]")
    model.setObjective(objective,GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
        "objective_value":model.ObjVal if model.SolCount else None,"complete_route_count":len(routes)}
    if model.SolCount:
        selected=[r for j,r in enumerate(routes) if theta[j].X>0.5]
        dispatch={str(p):next(k for k in range(K+1) if x[p,k].X>0.5) for p in periods}
        obj=sum(r["cost"] for r in selected)+sum(data["future_cost"][p][str(k)] for p,k in dispatch.items())
        result.update(selected_routes=selected,future_dispatch=dispatch)
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<1e-5}
    result["validation"] = CHECKS[-1]["full_constraint_validation"] if CHECKS else {"passed":False,"reason":"no_validated_incumbent"}
    result["decision_values"] = CHECKS[-1].get("primal_values",{}) if CHECKS else {}
    return result

if __name__=="__main__":cli(solve)
