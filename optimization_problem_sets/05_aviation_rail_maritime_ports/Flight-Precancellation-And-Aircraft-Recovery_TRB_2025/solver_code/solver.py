
import time

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_route_constraints',_ValidationPath(__file__).with_name('route_constraints.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

from collections import Counter
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

def solve(data):
    if "recovery_population" in data:
        from recovery_banks import solve_air_banks
        return solve_air_banks(data)
    import time as _budget_time
    data=dict(data);data["_constraint_check_deadline"]=_budget_time.monotonic()+3600
    flights=unique(data["flights"],"flights")
    aircraft=data["aircraft"];A=unique(list(aircraft),"aircraft")
    scenarios=data["scenarios"];S=unique(list(scenarios),"scenarios")
    bases=unique(list(data["base_requirement"]),"bases",False)
    probs={s:number(scenarios[s]["probability"],"probability",0,strict=True) for s in S}
    if abs(sum(probs.values())-1)>1e-9:raise ValueError("Scenario probabilities must sum to one")
    early={f:number(data["advance_cancel_cost"][f],"advance_cancel_cost",0) for f in flights}
    routes={};deadline=data["_constraint_check_deadline"]
    for s in S:
        sc=scenarios[s]
        for f in flights:
            if number(sc["cancel_cost"][f],"cancel_cost",0)<=early[f]:raise ValueError("Late cancellation must cost more than advance cancellation")
        for a in A:
            state=sc.get("aircraft_availability",{}).get(a,aircraft[a])
            start=str(state["airport"]);ready=number(state["ready_time"],"ready_time")
            horizon=number(sc["horizon"],"horizon")
            copies=[]
            for cp in sc["flight_copies"]:
                if cp["flight"] not in flights:raise ValueError("Unknown flight")
                if a not in cp["compatible_aircraft"]:continue
                dep=number(cp["departure"],"departure");arr=number(cp["arrival"],"arrival")
                if arr<=dep:raise ValueError("Flight arrival must follow departure")
                copies.append(cp)
            found=[]
            def walk(airport,available,path,used,cost,slots):
                if time.monotonic()>deadline:raise ValueError("Complete route enumeration timed out")
                found.append({"copies":path,"flights":sorted(used),"cost":cost,"slots":dict(slots),"end_base":airport})
                for cp in copies:
                    f=cp["flight"]
                    if f in used or cp["origin"]!=airport or cp["departure"]<available or cp["arrival"]>horizon:continue
                    swap=number(cp["swap_cost"][a],"swap_cost",0);delay=number(cp["delay_cost"],"delay_cost",0)
                    turn=number(cp.get("turnaround",aircraft[a]["turnaround"]),"turnaround",0)
                    cslots=Counter(slots)
                    for slot,count in cp["slot_use"].items():cslots[slot]+=number(count,"slot_use",0,integer=True)
                    walk(str(cp["destination"]),cp["arrival"]+turn,path+[cp["id"]],used|{f},cost+swap+delay,cslots)
            if ready<=horizon:walk(start,ready,[],set(),0,Counter())
            routes[s,a]=found
    model=gp.Model("P0080_complete_route_BM");model.Params.OutputFlag=0
    x=model.addVars(flights,vtype=GRB.BINARY,name="advance_cancel")
    y=model.addVars(S,flights,vtype=GRB.BINARY,name="late_cancel")
    z={(s,a,j):model.addVar(vtype=GRB.BINARY,name=f"route[{s},{a},{j}]")
       for (s,a),rs in routes.items() for j in range(len(rs))}
    v=model.addVars(S,bases,lb=0,vtype=GRB.INTEGER,name="base_shortage")
    objective=gp.quicksum(early[f]*x[f] for f in flights)
    for s in S:
        sc=scenarios[s]
        objective+=probs[s]*(gp.quicksum(sc["cancel_cost"][f]*y[s,f] for f in flights)
          +gp.quicksum(r["cost"]*z[s,a,j] for a in A for j,r in enumerate(routes[s,a]))
          +gp.quicksum(number(data["base_penalty"][b],"base_penalty",0)*v[s,b] for b in bases))
        for f in flights:
            model.addConstr(gp.quicksum(z[s,a,j] for a in A for j,r in enumerate(routes[s,a]) if f in r["flights"])+x[f]+y[s,f]==1,name=f"2[{s},{f}]")
        for a in A:model.addConstr(gp.quicksum(z[s,a,j] for j in range(len(routes[s,a])))<=1,name=f"3[{s},{a}]")
        for o,cap in sc["slot_capacity"].items():
            model.addConstr(gp.quicksum(r["slots"].get(o,0)*z[s,a,j] for a in A for j,r in enumerate(routes[s,a]))<=number(cap,"slot_capacity",0,integer=True),name=f"4[{s},{o}]")
        used_slots=set(o for a in A for r in routes[s,a] for o in r["slots"])
        if not used_slots<=set(sc["slot_capacity"]):raise ValueError("Flight copy uses a slot without capacity")
        for b in bases:model.addConstr(gp.quicksum(z[s,a,j] for a in A for j,r in enumerate(routes[s,a]) if r["end_base"]==b)+v[s,b]>=number(data["base_requirement"][b],"base_requirement",0,integer=True),name=f"5[{s},{b}]")
    model.setObjective(objective,GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
        "objective_value":model.ObjVal if model.SolCount else None,"complete_route_counts":{s:{a:len(routes[s,a]) for a in A} for s in S}}
    if model.SolCount:
        result["advance_cancellations"]=[f for f in flights if x[f].X>0.5]
        result["recovery"]={s:{"late_cancellations":[f for f in flights if y[s,f].X>0.5],
            "routes":{a:[r for j,r in enumerate(routes[s,a]) if z[s,a,j].X>0.5] for a in A},
            "base_shortage":{b:v[s,b].X for b in bases}} for s in S}
        obj=sum(early[f] for f in result["advance_cancellations"])
        for s,r in result["recovery"].items():
            obj+=probs[s]*(sum(scenarios[s]["cancel_cost"][f] for f in r["late_cancellations"])+sum(route["cost"] for rs in r["routes"].values() for route in rs)+sum(data["base_penalty"][b]*val for b,val in r["base_shortage"].items()))
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<1e-5}
    result['validation']=getattr(model,'_full_constraint_validation',None)
    if model.SolCount:
        physical=_validation.check_solution(data,result)
        result['validation']['physical_routes']=physical
        result['validation']['passed']=result['validation']['passed'] and physical['passed']
        if not result['validation']['passed']:result['status']='validation_failed'
    result['decision_values']={v.VarName:v.X for v in model.getVars()} if model.SolCount else {}
    return result

if __name__=="__main__":cli(solve)
