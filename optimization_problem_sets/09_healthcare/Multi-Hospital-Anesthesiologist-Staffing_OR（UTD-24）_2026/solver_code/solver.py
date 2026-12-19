
import itertools
import math
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize, CHECKS

def solve(data):
    if 'hospital_population' in data:
        from hospital_shifts import solve_hospitals
        return solve_hospitals(data)
    I=unique(data["sets"]["I"],"I");S=unique(data["sets"]["S"],"S")
    f=data["first_stage"];p=data["parameters"];unc=data["budget_uncertainty"]
    tr,tq,cL,cN,cO,cI=[number(p[k],k,0) for k in ("t_r","t_q","c_L","c_N","c_O","c_I")]
    budget=number(unc["tau"],"tau",0)
    if budget>len(S):raise ValueError("tau exceeds number of locations")
    mean={s:number(unc["mean"][s],"mean",0) for s in S}
    dev={s:number(unc["deviation"][s],"deviation",0) for s in S}
    ranges=[range(max(0,math.ceil(mean[s]-dev[s]-1e-10)),math.floor(mean[s]+dev[s]+1e-10)+1) for s in S]
    demands=[]
    for values in itertools.product(*ranges):
        ratios=[abs(v-mean[s])/dev[s] if dev[s]>0 else (0 if abs(v-mean[s])<1e-9 else math.inf) for s,v in zip(S,values)]
        if sum(ratios)<=budget+1e-9:demands.append(dict(zip(S,values)))
    if not demands:raise ValueError("Empty integer demand uncertainty set")
    intervals=[]
    for demand in demands:
        row={}
        for s in S:
            lo=number(p["beta_1_L"],"beta_1_L")*demand[s]+number(p["beta_0_L"][s],"beta_0_L")
            hi=number(p["beta_1_U"],"beta_1_U")*demand[s]+number(p["beta_0_U"][s],"beta_0_U")
            if lo<0 or hi<lo:raise ValueError("Invalid billing interval")
            row[s]=(lo,hi)
        intervals.append(row)
    def bit(x,name):
        v=number(x,name,0,integer=True)
        if v>1:raise ValueError(name+" must be binary")
        return v
    available={i:bit(f["u_i_t"][i],"u") for i in I}
    compatible={(i,s):bit(f["v_i_s"][i][s],"v") for i in I for s in S}
    rank={(i,j):bit(f["r_i_j_t"][i][j],"r") for i in I for j in I}
    model=gp.Model("P0025_full_budget_robust_SPP");model.Params.OutputFlag=0
    x=model.addVars(I,S,vtype=GRB.BINARY,name="x")
    reserve=model.addVars(I,vtype=GRB.BINARY,name="p")
    theta=model.addVar(lb=0,name="worst_case_cost")
    for i in I:
        model.addConstr(reserve[i]<=sum(available[i]*compatible[i,s] for s in S))
        model.addConstr(reserve[i]+gp.quicksum(x[i,s] for s in S)<=1)
        for s in S:model.addConstr(x[i,s]<=available[i]*compatible[i,s])
        for j in I:model.addConstr(reserve[j]<=reserve[i]+1-rank[i,j])
    decisions={}
    for h,D in enumerate(demands):
        q=model.addVars(I,S,vtype=GRB.BINARY,name=f"q[{h}]");decisions[h]=q
        charge=model.addVars(S,lb=0,name=f"billing[{h}]")
        for i in I:
            model.addConstr(gp.quicksum(q[i,s] for s in S)<=1)
            for s in S:
                model.addConstr(q[i,s]<=reserve[i])
                for j in I:model.addConstr(q[j,s]<=q[i,s]+1-rank[i,j])
        for s in S:
            hours=gp.quicksum(tr*x[i,s]+tq*q[i,s] for i in I)
            for endpoint in intervals[h][s]:
                model.addConstr(charge[s]>=cO*(endpoint-hours))
                model.addConstr(charge[s]>=cI*(hours-endpoint))
        calls=gp.quicksum(q[i,s] for i in I for s in S)
        model.addConstr(theta>=cL*calls+cN*(gp.quicksum(reserve[i] for i in I)-calls)+gp.quicksum(charge[s] for s in S))
    model.setObjective(theta,GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
        "objective_value":model.ObjVal if model.SolCount else None,"complete_demand_count":len(demands)}
    if model.SolCount:
        result["regular_assignments"]={i:[s for s in S if x[i,s].X>0.5] for i in I}
        result["reserve"]=[i for i in I if reserve[i].X>0.5]
        policies=[];costs=[]
        for h,D in enumerate(demands):
            q=decisions[h]
            calls=sum(q[i,s].X for i in I for s in S)
            cost=cL*calls+cN*(sum(reserve[i].X for i in I)-calls)
            for s in S:
                hours=sum(tr*x[i,s].X+tq*q[i,s].X for i in I)
                cost+=max(cO*max(B-hours,0)+cI*max(hours-B,0) for B in intervals[h][s])
            costs.append(cost)
            policies.append({"demand":D,"callouts":{i:[s for s in S if q[i,s].X>0.5] for i in I},"cost":cost})
        result["policy"]=policies
        result["verification"]={"independent_worst_cost":max(costs),"objective_error":abs(max(costs)-model.ObjVal),
            "passed":abs(max(costs)-model.ObjVal)<1e-4,
            "billing_exactness":"Separable convex piecewise linear cost reaches its box maximum at interval endpoints"}
    result["validation"] = CHECKS[-1]["full_constraint_validation"]
    result["decision_values"] = CHECKS[-1].get("primal_values", {})
    return result

if __name__=="__main__":cli(solve)
