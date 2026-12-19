
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique
from constraint_validation import checked_optimize
from complete_air_check import check_events

def solve(data):
    if data.get('encoding')=='shared_three_event_calendar':
        from airport_model import solve_calendar
        return solve_calendar(data)
    flights=unique(data["mathcal_F"],"F")
    airports=unique(data["mathcal_K"],"K")
    sectors=unique(data["mathcal_J"],"J",False)
    times=[number(t,"T",1,integer=True) for t in data["mathcal_T"]]
    if times!=list(range(1,max(times)+1)):raise ValueError("T must be 1,...,H")
    paths={f:list(map(str,data["P_f"][f])) for f in flights}
    windows={}
    model=gp.Model("P0071_TFMP");model.Params.OutputFlag=0
    w={}
    for f in flights:
        path=paths[f]
        if path[0] not in airports or path[-1] not in airports or any(j not in sectors for j in path[1:-1]):
            raise ValueError("Invalid fixed flight path")
        if len(path)!=len(set(path)):raise ValueError("Repeated path elements require separate event identifiers")
        for j in path:
            ts=[number(t,"T_f_k",1,integer=True) for t in data["T_f_k"][f][j]]
            if ts!=list(range(min(ts),max(ts)+1)) or max(ts)>max(times):raise ValueError("Time window must be a contiguous subset of T")
            windows[f,j]=ts
            for t in ts:w[f,j,t]=model.addVar(vtype=GRB.BINARY,lb=int(t==ts[-1]),name=f"w[{f},{j},{t}]")
    def value(f,j,t):
        ts=windows[f,j]
        return 0 if t<ts[0] else 1 if t>=ts[-1] else w[f,j,t]
    def arr(f,j):return gp.quicksum(t*(value(f,j,t)-value(f,j,t-1)) for t in windows[f,j])
    objective=gp.LinExpr()
    for f in flights:
        cg=number(data["c_f_g"][f],"c_f_g",0);ca=number(data["c_f_a"][f],"c_f_a",0)
        departure=arr(f,paths[f][0]);arrival=arr(f,paths[f][-1])
        ground=departure-number(data["d_f"][f],"d_f")
        objective+=cg*ground+ca*(arrival-number(data["r_f"][f],"r_f")-ground)
        for j in paths[f]:
            for t in windows[f,j]:
                model.addConstr(value(f,j,t)>=value(f,j,t-1),name=f"7[{f},{j},{t}]")
        for j,k in zip(paths[f],paths[f][1:]):
            length=number(data["l_fj"][f][j],"l_fj",1,integer=True)
            for t in windows[f,j]:
                model.addConstr(value(f,k,t+length)<=value(f,j,t),name=f"5[{f},{j},{t}]")
    for t in times:
        for k in airports:
            dep=gp.quicksum(value(f,k,t)-value(f,k,t-1) for f in flights if paths[f][0]==k)
            arrs=gp.quicksum(value(f,k,t)-value(f,k,t-1) for f in flights if paths[f][-1]==k)
            model.addConstr(dep<=number(data["D_k_t"][k][str(t)],"D",0),name=f"2[{k},{t}]")
            model.addConstr(arrs<=number(data["A_k_t"][k][str(t)],"A",0),name=f"3[{k},{t}]")
        for j in sectors:
            occ=gp.quicksum(value(f,j,t)-value(f,path[path.index(j)+1],t)
                           for f,path in paths.items() if j in path[:-1])
            model.addConstr(occ<=number(data["S_j_t"][j][str(t)],"S",0),name=f"4[{j},{t}]")
    for previous,f in data["mathcal_C"]:
        previous,f=str(previous),str(f)
        if paths[previous][-1]!=paths[f][0]:raise ValueError("Connection airport mismatch")
        turn=number(data["s_f"][previous],"s_f",0,integer=True);k=paths[f][0]
        for t in windows[f,k]:
            model.addConstr(value(f,k,t)<=value(previous,k,t-turn),name=f"6[{previous},{f},{t}]")
    model.setObjective(objective,GRB.MINIMIZE);model.Params.TimeLimit=3600;model.Params.Threads=2;checked_optimize(model)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
            "objective_value":model.ObjVal if model.SolCount else None}
    if model.SolCount:
        arrivals={f:{j:next(t for t in windows[f,j] if w[f,j,t].X>0.5) for j in paths[f]} for f in flights}
        obj=0
        for f in flights:
            g=arrivals[f][paths[f][0]]-data["d_f"][f]
            a=arrivals[f][paths[f][-1]]-data["r_f"][f]-g
            obj+=data["c_f_g"][f]*g+data["c_f_a"][f]*a
        result["arrival_times"]=arrivals
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),
                               "passed":abs(obj-model.ObjVal)<1e-5}
        result['decision_values']={v.VarName:float(v.X) for v in model.getVars()}
        complete=model._full_constraint_validation
        events=check_events(data,arrivals,model.ObjVal)
        result['verification']={'passed':complete['passed'] and events['passed'],'coded_model':complete,'all_tex_constraints':events}
        if not result['verification']['passed']:raise ValueError('Full TFMP constraint validation failed')
    return result

if __name__=="__main__":cli(solve)
