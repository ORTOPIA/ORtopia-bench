
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

def solve(data):
    if data.get("rack_specific_skus"):
        from warehouse_routes import solve_warehouse
        return solve_warehouse(data)
    import time as _budget_time
    data=dict(data);data["_constraint_check_deadline"]=_budget_time.monotonic()+3600
    I=unique(data["orders"],"orders");R=unique(data["robots"],"robots");P=unique(data["pickers"],"pickers")
    S=unique(data["racks"],"racks");U=unique(data["skus"],"skus")
    if "__start" in S+R or "__end" in S+R:raise ValueError("Reserved endpoint identifier")
    o,e="__start","__end"
    nO={(i,u):number(data["order_demand"][i][u],"order_demand",0) for i in I for u in U}
    nS={(s,u):number(data["inventory"][s][u],"inventory",0) for s in S for u in U}
    weight={u:number(data["sku_weight"][u],"sku_weight",0) for u in U}
    volume={u:number(data["sku_volume"][u],"sku_volume",0) for u in U}
    h=number(data["handling_time"],"handling_time",0)
    q=number(data["max_orders"],"max_orders",0,integer=True)
    w=number(data["weight_capacity"],"weight_capacity",0);v=number(data["volume_capacity"],"volume_capacity",0)
    tR={(s,j):number(data["robot_travel"][s][j],"robot_travel",0) for s in S for j in S+[e] if s!=j}
    tP={(s,j):number(data["picker_travel"][s][j],"picker_travel",0) for s in S for j in S+[e] if s!=j}
    r0={(r,s):number(data["robot_initial"][r][s],"robot_initial",0) for r in R for s in S+[e]}
    p0={(p,s):number(data["picker_initial"][p][s],"picker_initial",0) for p in P for s in S+[e]}
    M=number(data["time_M"],"time_M",0,strict=True)
    # A serial feasible temporal schedule (if assignments are feasible) never needs
    # more than every route's travel plus every robot/rack SKU handling duration.
    temporal_bound=(len(R)*(len(S)+1)*max([0]+list(tR.values())+list(r0.values()))+
      len(P)*(len(S)+1)*max([0]+list(tP.values())+list(p0.values()))+len(R)*len(S)*len(U)*h)
    if M<temporal_bound+h*len(U)+max([0]+list(tR.values())+list(tP.values())):
        raise ValueError("time_M below conservative valid deactivation bound")
    model=gp.Model("P0174_complete_M0");model.Params.OutputFlag=0
    a=model.addVars(I,R,vtype=GRB.BINARY,name="alpha")
    b=model.addVars(R,S,vtype=GRB.BINARY,name="beta")
    g=model.addVars(P,S,vtype=GRB.BINARY,name="gamma")
    n=model.addVars(R,S,U,lb=0,name="quantity") # continuous, as selected (4.38)
    mu=model.addVars(R,S,U,vtype=GRB.BINARY,name="mu")
    arrival=model.addVars(R,S+[o,e],lb=0,name="epsilon")
    theta=model.addVars(P,S+[o,e],lb=0,name="theta")
    rho=model.addVars(R,S,lb=0,name="rho")
    C=model.addVar(lb=0,name="makespan")
    for i in I:model.addConstr(a.sum(i,"*")==1)
    for r in R:
        model.addConstr(a.sum("*",r)<=q)
        model.addConstr(gp.quicksum(weight[u]*n[r,s,u] for s in S for u in U)<=w)
        model.addConstr(gp.quicksum(volume[u]*n[r,s,u] for s in S for u in U)<=v)
        for u in U:model.addConstr(gp.quicksum(nO[i,u]*a[i,r] for i in I)==gp.quicksum(n[r,s,u] for s in S))
    for s in S:
        model.addConstr(g.sum("*",s)<=1);model.addConstr(g.sum("*",s)<=b.sum("*",s))
        for u in U:model.addConstr(n.sum("*",s,u)<=nS[s,u])
        for r in R:
            model.addConstr(b[r,s]<=g.sum("*",s));model.addConstr(b[r,s]<=mu.sum(r,s,"*"))
            model.addConstr(arrival[r,s]<=M*b[r,s]);model.addConstr(rho[r,s]<=M*b[r,s])
            for u in U:
                model.addConstr(mu[r,s,u]<=n[r,s,u]);model.addConstr(n[r,s,u]<=nS[s,u]*mu[r,s,u])
                model.addConstr(n[r,s,u]<=nS[s,u]*b[r,s])
            for p in P:
                model.addConstr(rho[r,s]>=arrival[r,s]-M*(2-b[r,s]-g[p,s]))
                model.addConstr(rho[r,s]>=theta[p,s]-M*(2-b[r,s]-g[p,s]))
        for p in P:model.addConstr(theta[p,s]<=M*g[p,s])
    def paths(resources,stops,visits,label):
        A=[(s,j) for s in [o]+stops for j in stops+[e] if s!=j]
        x={(r,s,j):model.addVar(vtype=GRB.BINARY,name=f"{label}[{r},{s},{j}]") for r in resources for s,j in A}
        order=model.addVars(resources,stops+[o,e],vtype=GRB.INTEGER,lb=0,ub=len(stops)+1,name=label+"_order")
        for r in resources:
            model.addConstr(order[r,o]==0)
            model.addConstr(gp.quicksum(x[r,o,j] for j in stops+[e])==1)
            model.addConstr(gp.quicksum(x[r,s,e] for s in [o]+stops)==1)
            for s in stops:
                model.addConstr(gp.quicksum(x[r,s,j] for j in stops+[e] if s!=j)==visits[r,s])
                model.addConstr(gp.quicksum(x[r,j,s] for j in [o]+stops if s!=j)==visits[r,s])
                model.addConstr(order[r,s]<=gp.quicksum(visits[r,j] for j in stops))
            for s,j in A:model.addConstr(order[r,s]+1-(len(stops)+2)*(1-x[r,s,j])<=order[r,j])
        return x
    delta=paths(R,S,b,"delta");eps=paths(P,S,g,"varepsilon")
    sigma=paths(S,R,{(s,r):b[r,s] for s in S for r in R},"sigma")
    for r in R:
        model.addConstr(C>=arrival[r,e])
        for j in S+[e]:model.addConstr(arrival[r,j]>=r0[r,j]*delta[r,o,j])
        for s in S:
            duration=h*mu.sum(r,s,"*")
            for j in S+[e]:
                if s!=j:model.addConstr(arrival[r,j]>=rho[r,s]+duration+tR[s,j]-M*(1-delta[r,s,j]))
            for rr in R:
                if r!=rr:model.addConstr(rho[rr,s]>=rho[r,s]+duration-M*(1-sigma[s,r,rr]))
    for p in P:
        for j in S+[e]:model.addConstr(theta[p,j]>=p0[p,j]*eps[p,o,j])
        for s in S:
            for j in S+[e]:
                if s==j:continue
                for r in R:model.addConstr(theta[p,j]>=rho[r,s]+h*mu.sum(r,s,"*")+tP[s,j]-M*(1-eps[p,s,j]))
    # Symmetry rows are valid only when initial states are exchangeable.
    if data.get("homogeneous_symmetry",False):
        if len({tuple(r0[r,s] for s in S+[e]) for r in R})!=1 or len({tuple(p0[p,s] for s in S+[e]) for p in P})!=1:
            raise ValueError("Symmetry requested for nonexchangeable resources")
        for p,pp in zip(P,P[1:]):model.addConstr(gp.quicksum((k+1)*g[p,s] for k,s in enumerate(S))<=gp.quicksum((k+1)*g[pp,s] for k,s in enumerate(S)))
        for r,rr in zip(R,R[1:]):model.addConstr(gp.quicksum((k+1)*a[i,r] for k,i in enumerate(I))<=gp.quicksum((k+1)*a[i,rr] for k,i in enumerate(I)))
    model.setObjective(C,GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),"objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        result["order_assignment"]={i:r for i in I for r in R if a[i,r].X>0.5}
        result["robot_arcs"]={r:[[s,j] for rr,s,j in delta if rr==r and delta[rr,s,j].X>0.5] for r in R}
        result["picker_arcs"]={p:[[s,j] for pp,s,j in eps if pp==p and eps[pp,s,j].X>0.5] for p in P}
        result["picks"]=[{"robot":r,"rack":s,"sku":u,"quantity":n[r,s,u].X,"start":rho[r,s].X} for r in R for s in S for u in U if n[r,s,u].X>1e-6]
        obj=max(arrival[r,e].X for r in R)
        result["verification"]={"independent_objective":obj,"passed":abs(obj-model.ObjVal)<1e-5}
    result['validation']=getattr(model,'_full_constraint_validation',None)
    result['decision_values']={v.VarName:v.X for v in model.getVars()} if model.SolCount else {}
    return result

if __name__=="__main__":cli(solve)
