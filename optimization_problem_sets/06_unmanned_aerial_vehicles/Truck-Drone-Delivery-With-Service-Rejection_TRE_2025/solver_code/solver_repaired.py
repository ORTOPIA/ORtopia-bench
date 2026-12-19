import argparse,json,pathlib,math
import gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)


def solve(d,limit=3600):
    if d.get('district_delivery',{}).get('encoding')=='commercial_districts_v1':
        import sys
        from site_deliveries import solve_campuses
        return solve_campuses(d,sys.modules[__name__],budget=limit)
    C=d['customers'];K=d['vehicles'];o=d['origin'];end=d['destination'];V=[o]+C+[end];I=[o]+C;J=C+[end];E=[(i,j) for i in I for j in J if i!=j];tt=d['truck_time'];td=d['drone_time'];T=d['horizon'];M=T+max(max(row) for row in tt)+max(max(row) for row in td)*2
    flights=[(i,j,l) for i in I for j in d['drone_eligible'] for l in J if len({i,j,l})==3 and td[i][j]+td[j][l]<=d['endurance']+1e-9 and d['demand'][str(j)]<=d['drone_capacity']]
    m=gp.Model('P145_static_truck_drone_source_repair');m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.MIPGap=0
    x=m.addVars([(i,j,k) for i,j in E for k in K],vtype=GRB.BINARY,name='truck');ride=m.addVars([(i,j,k) for i,j in E for k in K],vtype=GRB.BINARY,name='ride');y=m.addVars([(i,j,l,k) for i,j,l in flights for k in K],vtype=GRB.BINARY,name='sortie');a=m.addVars(V,K,lb=0,ub=T,name='truck_time');ad=m.addVars(C,K,lb=0,ub=T,name='drone_delivery');u=m.addVars(V,K,lb=0,ub=len(V),name='order');late=m.addVars(C,K,lb=0,name='late')
    allowed=set(map(tuple,d['E'])) if 'E' in d else {(i,j) for i,j in E if (i==o or i in d['truck_accessible']) and (j==end or j in d['truck_accessible'])}
    if not allowed<=set(E):raise ValueError('Allowed truck arcs must be loop-free source/customer/destination arcs')
    for i,j in E:
        if (i,j) not in allowed:
            for k in K:x[i,j,k].UB=0;ride[i,j,k].UB=0
    visit={(j,k):gp.quicksum(x[i,j,k] for i in I if i!=j) for j in C for k in K};drserved={(j,k):gp.quicksum(y[i,j,l,k] for i,jj,l in flights if jj==j) for j in C for k in K};active={k:gp.quicksum(x[o,j,k] for j in J) for k in K}
    for j in C:m.addConstr(gp.quicksum(visit[j,k]+drserved[j,k] for k in K)<=1)
    for k in K:
        m.addConstr(active[k]<=1);m.addConstr(gp.quicksum(x[i,end,k] for i in I)==active[k]);m.addConstr(a[o,k]==0);m.addConstr(u[o,k]==0)
        for j in C:
            m.addConstr(visit[j,k]==gp.quicksum(x[j,l,k] for l in J if l!=j));m.addConstr(a[j,k]<=T*visit[j,k]);m.addConstr(ad[j,k]<=T*drserved[j,k]);m.addConstr(late[j,k]>=a[j,k]-d['deadline'][str(j)]);m.addConstr(late[j,k]>=ad[j,k]-d['deadline'][str(j)])
        m.addConstr(gp.quicksum(d['demand'][str(j)]*(visit[j,k]+drserved[j,k]) for j in C)<=d['truck_capacity'])
        for i,j in E:
            m.addConstr(ride[i,j,k]<=x[i,j,k]);m.addConstr(a[j,k]>=a[i,k]+tt[i][j]-M*(1-x[i,j,k]));m.addConstr(u[j,k]>=u[i,k]+1-len(V)*(1-x[i,j,k]))
        for i in I:
            takeoff=gp.quicksum(y[ii,j,l,k] for ii,j,l in flights if ii==i);m.addConstr(takeoff<=1)
            if i!=o:m.addConstr(takeoff<=visit[i,k])
            else:m.addConstr(takeoff<=active[k])
        for l in J:
            land=gp.quicksum(y[i,j,ll,k] for i,j,ll in flights if ll==l);m.addConstr(land<=1)
            if l!=end:m.addConstr(land<=visit[l,k])
            else:m.addConstr(land<=active[k])
        for i,j,l in flights:
            m.addConstr(ad[j,k]>=a[i,k]+td[i][j]-M*(1-y[i,j,l,k]));m.addConstr(a[l,k]>=ad[j,k]+td[j][l]-M*(1-y[i,j,l,k]));m.addConstr(u[l,k]>=u[i,k]+1-len(V)*(1-y[i,j,l,k]))
        # One drone flows from departure to return, either riding a selected
        # truck arc or flying a complete launch-customer-recovery sortie.
        for v in V:
            outgoing=gp.quicksum(ride[i,j,k] for i,j in E if i==v)+gp.quicksum(y[i,j,l,k] for i,j,l in flights if i==v)
            incoming=gp.quicksum(ride[i,j,k] for i,j in E if j==v)+gp.quicksum(y[i,j,l,k] for i,j,l in flights if l==v)
            m.addConstr(outgoing-incoming==(active[k] if v==o else -active[k] if v==end else 0))
    truckcost=gp.quicksum(d['truck_cost']*tt[i][j]*x[i,j,k] for i,j in E for k in K);dronecost=gp.quicksum(d['drone_cost']*(td[i][j]+td[j][l])*y[i,j,l,k] for i,j,l in flights for k in K);delaycost=gp.quicksum(d['alpha'][str(j)]*late[j,k] for j in C for k in K);reject=gp.quicksum(d['beta'][str(j)]*(1-gp.quicksum(visit[j,k]+drserved[j,k] for k in K)) for j in C);m.setObjective(truckcost+dronecost+delaycost+reject)
    for v in x.values():v.Start=0
    for v in y.values():v.Start=0
    # Construct a full truck route start when its finite payload permits.
    if len(K)==1 and sum(d['demand'].values())<=d['truck_capacity'] and set(C)<=set(d['truck_accessible']):
        path=[o];pending=set(C)
        while pending:
            j=min(pending,key=lambda j:tt[path[-1]][j]);path.append(j);pending.remove(j)
        path.append(end)
        for i,j in zip(path,path[1:]):x[i,j,K[0]].Start=1
    m.optimize();result={'status':{2:'optimal',3:'infeasible',9:'time_limit'}.get(m.Status,str(m.Status)),'objective_value':None,'method':'Gurobi MILP; static snapshot source repair'}
    if not m.SolCount:return result
    complete_check=_validation.audit_gurobi_model(m)
    routes=[];served=[];issues=[];TC=DC=LC=0.
    for k in K:
        arcs=[(i,j) for i,j in E if x[i,j,k].X>.5];selected=[(i,j,l) for i,j,l in flights if y[i,j,l,k].X>.5]
        if not arcs:continue
        route=[o];remain=list(arcs)
        while route[-1]!=end and len(route)<=len(V):
            nxt=[j for i,j in remain if i==route[-1]]
            if len(nxt)!=1:issues.append('truck flow');break
            remain.remove((route[-1],nxt[0]));route.append(nxt[0])
        if remain or route[-1]!=end:issues.append('unconnected route')
        served+=route[1:-1]+[j for i,j,l in selected];payload=sum(d['demand'][str(j)] for j in route[1:-1]+[j for i,j,l in selected])
        if payload>d['truck_capacity']+1e-6:issues.append('payload')
        for i,j in zip(route,route[1:]):
            TC+=d['truck_cost']*tt[i][j]
            if a[j,k].X<a[i,k].X+tt[i][j]-1e-5:issues.append('truck time')
        intervals=[]
        for i,j,l in selected:
            if i not in route or l not in route or route.index(i)>=route.index(l):issues.append('launch/recovery')
            if td[i][j]+td[j][l]>d['endurance']+1e-6 or ad[j,k].X<a[i,k].X+td[i][j]-1e-5 or a[l,k].X<ad[j,k].X+td[j][l]-1e-5:issues.append('drone time/endurance')
            intervals.append((route.index(i),route.index(l)));DC+=d['drone_cost']*(td[i][j]+td[j][l])
        intervals.sort()
        if any(b>c for (aa,b),(c,dd) in zip(intervals,intervals[1:])):issues.append('overlapping drone flights')
        for j in C:LC+=d['alpha'][str(j)]*max(0.,a[j,k].X-d['deadline'][str(j)],ad[j,k].X-d['deadline'][str(j)])
        if a[end,k].X>T+1e-6:issues.append('horizon')
        routes.append({'vehicle':k,'truck_route':route,'truck_times':{str(i):a[i,k].X for i in route},'drone_sorties':[{'launch':i,'customer':j,'recover':l,'delivery_time':ad[j,k].X,'launch_time':a[i,k].X,'recovery_time':a[l,k].X} for i,j,l in selected],'payload':payload})
    if len(served)!=len(set(served)):issues.append('duplicate service')
    unserved=sorted(set(C)-set(served));RC=sum(d['beta'][str(j)] for j in unserved);obj=TC+DC+LC+RC
    if abs(obj-m.ObjVal)>1e-5*(1+abs(obj)):issues.append('objective')
    result.update(objective_value=m.ObjVal,best_bound=m.ObjBound,mip_gap=m.MIPGap,routes=routes,unserved=unserved,costs={'truck':TC,'drone':DC,'delay':LC,'unserved':RC},validation={'passed':not issues,'issues':issues,'customers_total':len(C),'served':len(served),'unserved':len(unserved),'objective_recomputed':obj})
    result['validation']['coded_model']=complete_check
    result['validation']['passed']=result['validation']['passed'] and complete_check['passed']
    result['decision_values']={v.VarName:v.X for v in m.getVars()}
    if not result['validation']['passed']:result['status']='validation_failed'
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--instance',required=True);p.add_argument('--output',required=True);p.add_argument('--time-limit',type=float,default=3600);a=p.parse_args();r=solve(json.loads(pathlib.Path(a.instance).read_text('utf-8-sig')),a.time_limit);pathlib.Path(a.output).write_text(json.dumps(r,ensure_ascii=False,indent=2,allow_nan=False),'utf-8')
