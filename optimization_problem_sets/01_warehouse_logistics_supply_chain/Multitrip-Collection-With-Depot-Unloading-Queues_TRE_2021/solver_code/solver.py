
import itertools

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_trip_constraints',_ValidationPath(__file__).with_name('trip_constraints.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)

import math
import time
import gurobipy as gp
from gurobipy import GRB
from solver_support import cli, number, unique, checked_optimize

def solve(data):
    if data.get('collection_metric')=='shared-wheel-pickups-v2':
        from collection_wheel import wheel_solve
        return wheel_solve(data)
    import time as _budget_time
    data=dict(data);data["_constraint_check_deadline"]=_budget_time.monotonic()+3600
    customers=data["customers"];I=unique(list(customers),"customers")
    depot=str(data["depot"]);Q=number(data["Q"],"Q",0,strict=True)
    m=number(data["m"],"m",1,integer=True);C=number(data["C"],"C",0,integer=True)
    horizon=number(data["T"],"T",0,strict=True);L=number(data["L"],"L",0,strict=True);delta=number(data["delta"],"delta",0)
    P=math.ceil(horizon/L);boundaries=[min(i*L,horizon) for i in range(P+1)]
    q={i:number(customers[i]["demand"],"demand",0,strict=True) for i in I}
    early={i:number(customers[i]["earliest"],"earliest",0) for i in I}
    late={i:number(customers[i]["latest"],"latest",0) for i in I}
    service={i:number(customers[i]["service"],"service",0) for i in I};service[depot]=0
    nodes=[depot]+I
    travel={(i,j):service[i]+number(data["driving_time"][i][j],"driving_time",0) for i in nodes for j in nodes if i!=j}
    distance={(i,j):number(data["distance"][i][j],"distance",0) for i in nodes for j in nodes if i!=j}
    routes=[];deadline=data["_constraint_check_deadline"]
    def sequences(prefix=(),load=0,earliest_start=0):
        if time.monotonic()>deadline:raise ValueError("Exact trip generation timed out")
        if prefix:yield prefix
        last=prefix[-1] if prefix else depot
        for i in I:
            if i in prefix or load+q[i]>Q:continue
            at=max(early[i],earliest_start+travel[last,i])
            if at>late[i]:continue
            yield from sequences(prefix+(i,),load+q[i],at)
    for seq in sequences():
            size=len(seq)
            if time.monotonic()>deadline:raise ValueError("Exact trip generation timed out")
            load=sum(q[i] for i in seq)
            if load>Q:continue
            cost=sum(distance[i,j] for i,j in zip((depot,)+seq,seq+(depot,)))
            for u in range(P):
                ends=[v for v in range(u+1,P+1) if boundaries[v]-boundaries[u]>=delta*load-1e-10]
                if not ends:continue
                v=ends[0]
                starts=[0.0]*size
                starts[-1]=min(late[seq[-1]],boundaries[u]-travel[seq[-1],depot])
                for j in range(size-2,-1,-1):starts[j]=min(late[seq[j]],starts[j+1]-travel[seq[j],seq[j+1]])
                departure=starts[0]-travel[depot,seq[0]]
                if departure<0 or any(starts[j]<early[i]-1e-9 for j,i in enumerate(seq)):continue
                routes.append({"sequence":seq,"departure":departure,"return":starts[-1]+travel[seq[-1],depot],
                    "service_starts":starts,"finish":boundaries[v],"slots":list(range(u,v)),"cost":cost})
    model=gp.Model("P0094_full_SPM");model.Params.OutputFlag=0
    x=model.addVars(range(len(routes)),vtype=GRB.BINARY,name="theta")
    for i in I:model.addConstr(gp.quicksum(x[j] for j,r in enumerate(routes) if i in r["sequence"])==1,name=f"45[{i}]")
    events=sorted(set(r["departure"] for r in routes)|set(r["finish"] for r in routes))
    for t in events:model.addConstr(gp.quicksum(x[j] for j,r in enumerate(routes) if r["departure"]<=t<r["finish"])<=m,name=f"46[{t}]")
    for u in range(P):model.addConstr(gp.quicksum(x[j] for j,r in enumerate(routes) if u in r["slots"])<=C,name=f"47[{u}]")
    model.setObjective(gp.quicksum(r["cost"]*x[j] for j,r in enumerate(routes)),GRB.MINIMIZE);checked_optimize(model,data)
    result={"status":{2:"Optimal",3:"Infeasible",9:"TimeLimit"}.get(model.Status,str(model.Status)),
        "objective_value":model.ObjVal if model.SolCount else None,"nondominated_trip_count":len(routes),
        "completeness":"Every customer sequence and unloading start is enumerated. Latest feasible departure and shortest feasible reservation dominate all other timings with the same distance and customer coverage."}
    if model.SolCount:
        selected=[r for j,r in enumerate(routes) if x[j].X>0.5]
        obj=sum(r["cost"] for r in selected);result["trips"]=selected
        result["verification"]={"independent_objective":obj,"objective_error":abs(obj-model.ObjVal),"passed":abs(obj-model.ObjVal)<1e-5}
    result['validation']=getattr(model,'_full_constraint_validation',None)
    if model.SolCount:
        physical=_validation.check_solution(data,result)
        result['validation']['physical_trip_model']=physical
        result['validation']['passed']=result['validation']['passed'] and physical['passed']
        if not result['validation']['passed']:result['status']='validation_failed'
    result['decision_values']={v.VarName:v.X for v in model.getVars()} if model.SolCount else {}
    return result

if __name__=="__main__":cli(solve)
