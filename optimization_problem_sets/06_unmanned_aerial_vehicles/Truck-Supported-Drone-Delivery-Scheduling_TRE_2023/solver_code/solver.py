
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

def solve(data):
    if data.get('rendezvous_complete_grid')=='paired_deadline_dispatch_v1':
        from rendezvous_parcels import solve_parcels
        return solve_parcels(data)
    O=unique(data["road_nodes"],"road_nodes");C=unique(data["customers"],"customers")
    K=unique(data["trucks"],"trucks");D=unique(data["drones_per_truck"],"drones")
    o=str(data["start"]);e=str(data["end"])
    if o==e or o not in O or e not in O or set(O)&set(C):raise ValueError("Disjoint road/customer nodes and distinct depot copies required")
    Om=[i for i in O if i!=e];Op=[i for i in O if i!=o];O0=[i for i in O if i not in (o,e)];N=O+C
    A=[(i,j) for i in Om for j in Op if i!=j]
    B=A+[(i,c) for i in Om for c in C]+[(c,j) for c in C for j in Op]
    tk={(i,j):number(data["truck_time"][i][j],"truck_time",0) for i,j in A}
    td={(i,c):number(data["drone_time"][i][c],"drone_time",0) for i in O for c in C}
    if tk[o,e]!=0:raise ValueError("Idle depot-copy arc must have zero duration")
    q={c:number(data["demand"][c],"demand",0) for c in C};deadline={c:number(data["deadline"][c],"deadline",0) for c in C}
    cap=number(data["truck_capacity"],"truck_capacity",0)
    cost={s:number(data["cost"][s],"cost",0) for s in ("fixed","truck","drone","late")}
    M=number(data["M"],"M",0,strict=True)
    maxedge=max([0]+list(tk.values())+list(td.values()))
    if M<(len(N)+1)*maxedge:raise ValueError("M below conservative earliest-schedule deactivation bound")
    model=gp.Model("P0189_complete_M2");model.Params.OutputFlag=0
    a={(i,j,k):model.addVar(vtype=GRB.BINARY,name=f"alpha[{i},{j},{k}]") for i,j in A for k in K}
    b={(i,j,d,k):model.addVar(vtype=GRB.BINARY,name=f"beta[{i},{j},{d},{k}]") for i,j in B for d in D for k in K}
    use=model.addVars(K,vtype=GRB.BINARY,name="epsilon")
    t=model.addVars(N,K,lb=0,name="delta")
    mu=model.addVars(N,K,lb=0,ub=len(O),vtype=GRB.INTEGER,name="mu")
    phi=model.addVars(N,D,K,lb=0,ub=len(N),vtype=GRB.INTEGER,name="phi")
    plus=model.addVars(C,K,lb=0,name="late");minus=model.addVars(C,K,lb=0,name="early")
    for k in K:
        model.addConstr(t[o,k]==0);model.addConstr(a[o,e,k]==1-use[k])
        model.addConstr(gp.quicksum(a[o,j,k] for j in Op)==1)
        model.addConstr(gp.quicksum(a[i,e,k] for i in Om)==1)
        for j in O0:
            out=gp.quicksum(a[j,i,k] for i in Op if i!=j);inc=gp.quicksum(a[i,j,k] for i in Om if i!=j)
            model.addConstr(out==inc);model.addConstr(out<=1)
        for i,j in A:
            model.addConstr(t[j,k]>=t[i,k]+tk[i,j]-M*(1-a[i,j,k]))
            model.addConstr(mu[i,k]-mu[j,k]<=len(O)*(1-a[i,j,k])-1)
        model.addConstr(gp.quicksum(q[c]*b[i,c,d,k] for i in Om for c in C for d in D)<=cap)
        for c in C:
            served=gp.quicksum(b[i,c,d,k] for i in Om for d in D)
            model.addConstr(t[c,k]-deadline[c]*served==plus[c,k]-minus[c,k])
        for d in D:
            model.addConstr(gp.quicksum(b[o,j,d,k] for j in Op+C)==1)
            model.addConstr(gp.quicksum(b[i,e,d,k] for i in Om+C)==1)
            for j in O0+C:
                out=gp.quicksum(b[j,v,d,k] for u,v in B if u==j)
                inc=gp.quicksum(b[u,j,d,k] for u,v in B if v==j)
                model.addConstr(out==inc);model.addConstr(out<=1)
            for i in Om:model.addConstr(gp.quicksum(b[i,c,d,k] for c in C)<=1)
            for j in Op:model.addConstr(gp.quicksum(b[c,j,d,k] for c in C)<=1)
            for i,j in B:model.addConstr(phi[i,d,k]-phi[j,d,k]<=len(N)*(1-b[i,j,d,k])-1)
            for i,j in A:
                model.addConstr(b[i,j,d,k]<=a[i,j,k])
                model.addConstr(t[j,k]>=t[i,k]+tk[i,j]-M*(1-b[i,j,d,k]))
            for c in C:
                model.addConstr(use[k]>=gp.quicksum(b[i,c,d,k] for i in Om))
                for i in Om:
                    model.addConstr(t[c,k]>=t[i,k]+td[i,c]-M*(1-b[i,c,d,k]))
                    model.addConstr(b[i,c,d,k]<=gp.quicksum(a[i,j,k] for j in Op if i!=j))
                    for j in Op:model.addConstr(t[j,k]>=t[i,k]-M*(2-b[i,c,d,k]-b[c,j,d,k]))
                for j in Op:
                    model.addConstr(t[j,k]>=t[c,k]+td[j,c]-M*(1-b[c,j,d,k]))
                    model.addConstr(b[c,j,d,k]<=gp.quicksum(a[i,j,k] for i in Om if i!=j))
    for c in C:
        model.addConstr(gp.quicksum(b[i,c,d,k] for i in Om for d in D for k in K)==1)
        model.addConstr(gp.quicksum(b[c,j,d,k] for j in Op for d in D for k in K)==1)
    costs=[cost["fixed"]*use.sum(),cost["truck"]*gp.quicksum(tk[i,j]*v for (i,j,k),v in a.items()),
      cost["drone"]*gp.quicksum(td[i,c]*b[i,c,d,k] for i in Om for c in C for d in D for k in K)+cost["drone"]*gp.quicksum(td[j,c]*b[c,j,d,k] for j in Op for c in C for d in D for k in K),cost["late"]*plus.sum()]
    model.setObjective(gp.quicksum(costs),GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),"objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        result["validation"]=model._full_constraint_validation
        result["variables"]={v.VarName:v.X for v in model.getVars()}
        result["truck_arcs"]={k:[[i,j] for i,j in A if a[i,j,k].X>0.5] for k in K}
        result["drone_arcs"]={k:{d:[[i,j] for i,j in B if b[i,j,d,k].X>0.5] for d in D} for k in K}
        obj=sum(v.getValue() for v in costs);result["cost_components"]=[v.getValue() for v in costs]
        result["verification"]={"independent_objective":obj,"passed":abs(obj-model.ObjVal)<1e-5}
    if model.SolCount and not result["verification"]["passed"]:raise ValueError("Independent objective check failed")
    return result

if __name__=="__main__":cli(solve)
