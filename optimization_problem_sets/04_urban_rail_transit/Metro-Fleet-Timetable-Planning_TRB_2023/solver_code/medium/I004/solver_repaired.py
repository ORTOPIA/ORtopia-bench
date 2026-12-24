from __future__ import annotations
from constraint_validation import checked_optimize
import argparse,json,pathlib,math,collections
import gurobipy as gp
from gurobipy import GRB

def solve(data,limit=3600):
    raw=data['original_input'];L=raw['L'];D=raw['D'];K=raw['K'];H=data['network_end_minute'];service_end=sum(raw['time_period_duration'].values());arcs=[]
    def add(l,kind,u,v,t,dt,depot=None,direction=None):
        if t+dt<=H:arcs.append({'id':len(arcs),'line':l,'kind':kind,'u':u,'v':v,'start':t,'end':t+dt,'depot':depot,'direction':direction})
    for l in L:
        travel=raw['line_travel_time'][l];dead=data['depot_access_minutes'][l]
        for t in range(H+1):
            for s in ['Aup','Bup','Bdown','Adown']:add(l,'wait',s,s,t,1)
            if t<service_end:
                add(l,'service','Aup','Bup',t,travel,direction=0);add(l,'service','Bdown','Adown',t,travel,direction=1)
            add(l,'turn','Bup','Bdown',t,data['turnaround_minutes']);add(l,'turn','Adown','Aup',t,data['turnaround_minutes'])
            if t<service_end:
                add(l,'pull_out','d1','Aup',t,dead,'d1');add(l,'pull_out','d2','Bdown',t,dead,'d2')
            add(l,'pull_in','Adown','d1',t,dead,'d1');add(l,'pull_in','Bup','d2',t,dead,'d2')
    m=gp.Model('P409_source_r_variable_time_network');m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.MIPGap=0
    x=m.addVars(len(arcs),vtype=GRB.BINARY,name='x');z=m.addVars(D,vtype=GRB.INTEGER,lb=0,ub=raw['c_d'],name='z');r=m.addVars(D,L,vtype=GRB.INTEGER,lb=0,name='r');phi=m.addVars([0,1],L,K,lb=0,name='phi')
    m.addConstr(gp.quicksum(z.values())<=sum(raw['c_d'].values()))
    for d in D:m.addConstr(gp.quicksum(r[d,l] for l in L)<=z[d])
    outgoing=collections.defaultdict(list);incoming=collections.defaultdict(list);outD=collections.defaultdict(list);inD=collections.defaultdict(list);depart=collections.defaultdict(list);arrive=collections.defaultdict(list)
    for a in arcs:
        idx=a['id'];l=a['line']
        if a['kind']=='pull_out':outD[l,a['depot'],a['start']].append(idx)
        else:outgoing[l,a['u'],a['start']].append(idx)
        if a['kind']=='pull_in':inD[l,a['depot'],a['end']].append(idx)
        else:incoming[l,a['v'],a['end']].append(idx)
        if a['kind']=='service':depart[l,a['direction'],a['start']].append(idx);arrive[l,a['direction'],a['end']].append(idx)
    for node in set(outgoing)|set(incoming):m.addConstr(gp.quicksum(x[i] for i in outgoing[node])-gp.quicksum(x[i] for i in incoming[node])==0)
    for l in L:
        for d in D:
            cum=gp.LinExpr()
            for t in range(H+1):
                cum+=gp.quicksum(x[i] for i in outD[l,d,t])-gp.quicksum(x[i] for i in inD[l,d,t])
                m.addConstr(cum==0 if t==H else cum<=r[d,l])
        head=math.ceil(raw['min_headway'][l]/60)
        for direction in [0,1]:
            for t in range(H+1):
                for events in [depart,arrive]:m.addConstr(gp.quicksum(x[i] for tt in range(t,min(H+1,t+head)) for i in events[l,direction,tt])<=1)
    frequency={};start=0
    for k in K:
        end=start+raw['time_period_duration'][k]
        for l in L:
            for direction in [0,1]:
                members=[a['id'] for a in arcs if a['kind']=='service' and a['line']==l and a['direction']==direction and start<=a['start']<end];frequency[direction,l,k]=members
                count=gp.quicksum(x[i] for i in members);target=raw['expected_frequency'][l][k];m.addConstr(phi[direction,l,k]>=target-count);m.addConstr(phi[direction,l,k]>=count-target)
        start=end
    cost=gp.quicksum(raw['vehicle_cost_per_unit']*z[d] for d in D);dev=gp.quicksum(phi.values());m.setObjective(data['omega_cost']*cost+data['omega_deviation']*dev)
    checked_optimize(m);result={'status':'optimal' if m.Status==2 else 'time_limit','objective_value':None,'method':'Gurobi MILP','objective_case':data['case']}
    if not m.SolCount:return result
    selected=[a for a in arcs if x[a['id']].X>.5];rv={(d,l):round(r[d,l].X) for d in D for l in L};zv={d:round(z[d].X) for d in D};issues=[]
    count={str(key):sum(x[i].X>.5 for i in vals) for key,vals in frequency.items()};deviation=sum(abs(raw['expected_frequency'][l][k]-count[str((di,l,k))]) for di,l,k in frequency);costv=sum(zv.values())*raw['vehicle_cost_per_unit']
    balance=collections.Counter();stock={(d,l):rv[d,l] for d in D for l in L}
    for a in selected:
        l=a['line']
        if a['kind']!='pull_out':balance[l,a['u'],a['start']]+=1
        if a['kind']!='pull_in':balance[l,a['v'],a['end']]-=1
    if any(balance.values()):issues.append('station balance')
    for l in L:
        for d in D:
            for t in range(H+1):
                stock[d,l]+=sum(a['kind']=='pull_in' and a['depot']==d and a['line']==l and a['end']==t for a in selected)-sum(a['kind']=='pull_out' and a['depot']==d and a['line']==l and a['start']==t for a in selected)
                if stock[d,l]<0:issues.append('negative depot inventory')
            if stock[d,l]!=rv[d,l]:issues.append('end depot inventory')
        for di in [0,1]:
            for field in ['start','end']:
                tt=sorted(a[field] for a in selected if a['kind']=='service' and a['line']==l and a['direction']==di)
                if any(b-a+1e-8<raw['min_headway'][l]/60 for a,b in zip(tt,tt[1:])):issues.append('headway')
    for d in D:
        if not sum(rv[d,l] for l in L)<=zv[d]<=raw['c_d'][d]:issues.append('fleet capacity')
    obj=data['omega_cost']*costv+data['omega_deviation']*deviation
    if abs(obj-m.ObjVal)>1e-6:issues.append('objective')
    result.update(objective_value=m.ObjVal,best_bound=m.ObjBound,mip_gap=m.MIPGap,investment_cost=costv,total_frequency_deviation=deviation,allocated_fleet=zv,assigned_fleet={str(k):v for k,v in rv.items()},service_counts=count,selected_arcs=selected,validation={'passed':not issues,'issues':issues,'station_nodes_checked':len(balance),'depot_time_points_checked':len(L)*len(D)*(H+1),'services':sum(a['kind']=='service' for a in selected)})
    result['decision_values']={v.VarName:float(v.X) for v in m.getVars()}
    result['full_constraint_validation']=m._full_constraint_validation
    result['validation']['passed']=result['validation']['passed'] and m._full_constraint_validation['passed']
    if not result['validation']['passed']:raise ValueError('Complete model constraint validation failed')
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--instance',required=True);p.add_argument('--output',required=True);p.add_argument('--time-limit',type=float,default=3600);a=p.parse_args();res=solve(json.loads(pathlib.Path(a.instance).read_text('utf-8-sig')),a.time_limit);pathlib.Path(a.output).write_text(json.dumps(res,ensure_ascii=False,indent=2,allow_nan=False),'utf-8')
