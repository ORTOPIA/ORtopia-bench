"""First-stage original trip-chain model (7)–(9), (61); preserve its schedule for downstream transfer."""
from pathlib import Path
import argparse,json
import gurobipy as gp
from gurobipy import GRB
def solve(d,limit):
    ids=d['service_trips'];n=len(ids);assert ids==list(range(n)) and d['origin']==['origin'] and d['destination']==['depot']
    start=d['start'];ready=[a+b+c for a,b,c in zip(d['end'],d['service_duration'],d['deadhead_duration'])]
    assert min(d['service_duration'])>0 and d['procurement_unit_cost']>0
    M=d['big_M'];m=gp.Model();m.Params.OutputFlag=0;m.Params.TimeLimit=limit;m.Params.Threads=1;m.Params.MIPGap=0
    arcs=[(i,j) for i in ids for j in ids if i!=j];x=m.addVars(arcs,vtype=GRB.BINARY,name='connect')
    origin=m.addVars(ids,vtype=GRB.BINARY,name='depot_start');dest=m.addVars(ids,vtype=GRB.BINARY,name='depot_end')
    for i in ids:
        m.addConstr(x.sum(i,'*')+dest[i]==1)
        m.addConstr(x.sum(i,'*')+dest[i]-x.sum('*',i)-origin[i]==0)
    for i,j in arcs:m.addConstr(ready[i]<=start[j]+M*(1-x[i,j]))
    m.setObjective(d['procurement_unit_cost']*origin.sum(),GRB.MINIMIZE);m.optimize()
    out={'instance_id':d['metadata']['instance_id'],'native_status':m.Status,'status':'OPTIMAL' if m.Status==GRB.OPTIMAL else str(m.Status),'incumbents':m.SolCount,
         'runtime_seconds':m.Runtime,'conditional_stage':'original first-step bus scheduling only','whole_second_stage_solved':False}
    if m.SolCount:
        route=[(i,j) for i,j in arcs if x[i,j].X>.5];a=[i for i in ids if origin[i].X>.5];z=[i for i in ids if dest[i].X>.5]
        out.update(objective_value=m.ObjVal,native_bound=m.ObjBound,fleet_size=len(a),selected_service_arcs=route,selected_origin_trips=a,selected_terminal_trips=z)
    m.dispose();return out
