
import itertools
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize, CHECKS

def solve(data):
    if "sampled_demands" in data:
        from production_routes import solve_distribution
        return solve_distribution(data)[0]
    N=unique(data["nodes"],"nodes");depot=str(data["depot"])
    if N[0]!=depot:raise ValueError("Put depot first in the ordered node list")
    customers=N[1:];T=list(range(1,number(data["periods"],"periods",1,integer=True)+1))
    K=list(range(number(data["vehicles"],"vehicles",1,integer=True)))
    scenarios=data["scenarios"];W=list(scenarios)
    probs={w:number(scenarios[w]["probability"],"probability",0) for w in W}
    if not W or abs(sum(probs.values())-1)>1e-9:raise ValueError("Scenario probabilities must sum to one")
    C=number(data["production_capacity"],"production_capacity",0);Q=number(data["vehicle_capacity"],"vehicle_capacity",0,strict=True)
    cap={i:number(data["storage"][i],"storage",0) for i in N}
    initial={i:number(data["initial_inventory"][i],"initial_inventory",0) for i in N}
    prodcost=number(data["production_cost"],"production_cost",0);setup=number(data["setup_cost"],"setup_cost",0)
    holding={i:number(data["holding_cost"][i],"holding_cost",0) for i in N}
    penalty={i:number(data["shortage_cost"][i],"shortage_cost",0) for i in customers}
    demand={(i,t,w):number(scenarios[w]["demand"][i][str(t)],"demand",0) for i in customers for t in T for w in W}
    E=list(itertools.combinations(N,2));cost={e:number(data["travel_cost"][e[0]][e[1]],"travel_cost",0) for e in E}
    model=gp.Model("P0030_full_2BF");model.Params.OutputFlag=0
    y=model.addVars(T,vtype=GRB.BINARY,name="setup")
    z=model.addVars(N,K,T,vtype=GRB.BINARY,name="visit")
    x={(i,j,k,t):model.addVar(vtype=GRB.INTEGER,lb=0,ub=2 if i==depot else 1,name=f"x[{i},{j},{k},{t}]") for i,j in E for k in K for t in T}
    prod=model.addVars(T,W,lb=0,name="production");inv=model.addVars(N,T,W,lb=0,name="inventory")
    q=model.addVars(customers,K,T,W,lb=0,name="delivery");short=model.addVars(customers,T,W,lb=0,name="shortage")
    objective=gp.quicksum(setup*y[t] for t in T)+gp.quicksum(cost[i,j]*x[i,j,k,t] for i,j in E for k in K for t in T)
    objective+=gp.quicksum(probs[w]*(prodcost*prod[t,w]+gp.quicksum(holding[i]*inv[i,t,w] for i in N)+gp.quicksum(penalty[i]*short[i,t,w] for i in customers)) for t in T for w in W)
    for t in T:
        for w in W:
            previous=lambda i:initial[i] if t==1 else inv[i,t-1,w]
            model.addConstr(previous(depot)+prod[t,w]==gp.quicksum(q[i,k,t,w] for i in customers for k in K)+inv[depot,t,w])
            model.addConstr(inv[depot,t,w]<=cap[depot])
            M=min(C,sum(demand[i,s,w] for i in customers for s in T if s>=t))
            model.addConstr(prod[t,w]<=M*y[t])
            for i in customers:
                model.addConstr(previous(i)+gp.quicksum(q[i,k,t,w] for k in K)+short[i,t,w]==demand[i,t,w]+inv[i,t,w])
                model.addConstr(inv[i,t,w]+demand[i,t,w]<=cap[i])
                mp=min(cap[i],Q,sum(demand[i,s,w] for s in T if s>=t))
                for k in K:model.addConstr(q[i,k,t,w]<=mp*z[i,k,t])
            for k in K:model.addConstr(gp.quicksum(q[i,k,t,w] for i in customers)<=Q*z[depot,k,t])
        for i in customers:model.addConstr(gp.quicksum(z[i,k,t] for k in K)<=1)
        for k in K:
            for i in N:model.addConstr(gp.quicksum(x[a,b,k,t] for a,b in E if i in (a,b))==2*z[i,k,t])
            for i in customers:model.addConstr(z[i,k,t]<=z[depot,k,t])
            for i,j in E:
                if i!=depot:
                    model.addConstr(x[i,j,k,t]<=z[i,k,t]);model.addConstr(x[i,j,k,t]<=z[j,k,t])
            for size in range(2,len(customers)+1):
                for subset in itertools.combinations(customers,size):
                    for e in subset:model.addConstr(gp.quicksum(x[i,j,k,t] for i,j in E if i in subset and j in subset)<=gp.quicksum(z[i,k,t] for i in subset)-z[e,k,t])
        for k in K[:-1]:
            model.addConstr(z[depot,k,t]>=z[depot,k+1,t])
            for j in range(len(customers)):
                model.addConstr(gp.quicksum(2**(j-i)*z[customers[i],k,t] for i in range(j+1))>=gp.quicksum(2**(j-i)*z[customers[i],k+1,t] for i in range(j+1)))
    model.setObjective(objective,GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
            "objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        result["first_stage"]={"setup":{str(t):y[t].X for t in T},"routes":[{"edge":[i,j],"vehicle":k,"period":t,"count":v.X} for (i,j,k,t),v in x.items() if v.X>0.5]}
        result["recourse"]={w:{"production":{str(t):prod[t,w].X for t in T},"inventory":{i:{str(t):inv[i,t,w].X for t in T} for i in N},"shortage":{i:{str(t):short[i,t,w].X for t in T} for i in customers}} for w in W}
        obj=sum(setup*v for v in result["first_stage"]["setup"].values())+sum(cost[tuple(r["edge"])]*r["count"] for r in result["first_stage"]["routes"])
        for w,r in result["recourse"].items():
            obj+=probs[w]*(prodcost*sum(r["production"].values())+sum(holding[i]*sum(r["inventory"][i].values()) for i in N)+sum(penalty[i]*sum(r["shortage"][i].values()) for i in customers))
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<1e-5}
    result["validation"] = CHECKS[-1]["full_constraint_validation"]
    result["decision_values"] = CHECKS[-1].get("primal_values", {})
    return result

if __name__=="__main__":cli(solve)
