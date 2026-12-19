import math,gurobipy as gp
from gurobipy import GRB

# Every coded constraint is checked; the accompanying review maps the complete TeX.
from pathlib import Path as _ValidationPath
import importlib.util as _validation_import
_validation_spec=_validation_import.spec_from_file_location(__name__+'_constraint_validation',_ValidationPath(__file__).with_name('constraint_validation.py'))
_validation=_validation_import.module_from_spec(_validation_spec)
_validation_spec.loader.exec_module(_validation)


def solve(data):
    if data.get('passenger_clock',{}).get('encoding')=='event_intervals_v1':
        from passenger_clock import solve_clock
        return solve_clock(data)
    d=data['completed_model_data'];V=d['nodes'];N=d['vehicles'];A=range(len(d['passengers']));passengers=d['passengers'];tick=d['tick_minutes'];H=round(d['horizon_minutes']/tick);turn=round(d['turnaround_minutes']/tick);rt={(i,j):round(d['flight_minutes'][f'{i}_{j}']/tick) for i in V for j in V if i!=j};E={(i,j):d['energy'][f'{i}_{j}'] for i,j in rt};C={(i,j):d['cost'][f'{i}_{j}'] for i,j in rt};minrt=min(rt.values());L=max(H*4,d['battery_capacity']*4+max(E.values())*2);bound=H//(turn+minrt);S=min(d['route_slots'],bound);M=range(1,S+1);vp=set(d['vertiports']);base=dict(zip(N,d['base']))
    if S<2:raise ValueError('Finite horizon cannot support compulsory departure and return')
    m=gp.Model('P161_full_physical_time_expansion');m.Params.Threads=2;m.Params.TimeLimit=3600;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-9;m.Params.MIPGap=1e-7
    launch={};byarc={};bytrip={};dep_events={};arr_events={};corridor={}
    for n in N:
        for s in M:
            for i,j in rt:
                if s==1 and i!=base[n]:continue
                if s==S and j!=base[n]:continue
                # At the last slot an active route must return to its base; this follows closed base flow.
                lo=s*turn+(s-1)*minrt;hi=H-rt[i,j]
                if j!=base[n]:hi=min(hi,H-rt[i,j]-turn-minrt)
                for t in range(lo,hi+1):
                    v=m.addVar(vtype=GRB.BINARY,name=f'flight_{i}_{j}_{s}_{n}_{t}');launch[i,j,s,n,t]=v;byarc.setdefault((i,j,s,n),[]).append((t,v));bytrip.setdefault((s,n),[]).append((i,j,t,v));dep_events.setdefault((i,n,t),[]).append(v);arr_events.setdefault((j,n,t+rt[i,j]),[]).append(v)
                    for q in range(t+1,t+rt[i,j]+1):corridor.setdefault((i,j,q),[]).append(v)
    x={(i,j,s,n):gp.quicksum(v for t,v in byarc.get((i,j,s,n),[])) for i,j in rt for s in M for n in N};active={(s,n):gp.quicksum(x[i,j,s,n] for i,j in rt) for s in M for n in N};arr=m.addVars(range(S+1),N,lb=0,ub=H,name='arrival');dep=m.addVars(range(S+1),N,lb=0,ub=H,name='departure');u=m.addVars(range(S+1),N,lb=d['minimum_battery'],ub=d['battery_capacity'],name='battery');charge=m.addVars(M,N,lb=0,ub=d['battery_capacity'],name='charge')
    for n in N:
        arr[0,n].UB=0;dep[0,n].UB=0;u[0,n].LB=u[0,n].UB=d['battery_capacity'];m.addConstr(active[1,n]==1,name=f'forced_depart2_{n}')
        m.addConstr(gp.quicksum(x[base[n],j,s,n] for j in V if j!=base[n] for s in M)==gp.quicksum(x[i,base[n],s,n] for i in V if i!=base[n] for s in M),name=f'closed_base3_{n}')
        for s in M:
            m.addConstr(active[s,n]<=1,name=f'one_arc4_{s}_{n}')
            if s<S:
                m.addConstr(active[s,n]>=active[s+1,n],name=f'prefix7_{s}_{n}')
                for j in V:m.addConstr(gp.quicksum(x[i,j,s,n] for i in V if i!=j)>=gp.quicksum(x[j,i,s+1,n] for i in V if i!=j),name=f'continuity5_{j}_{s}_{n}')
            at=gp.quicksum((t+rt[i,j])*v for i,j,t,v in bytrip.get((s,n),[]));travel=gp.quicksum(rt[i,j]*x[i,j,s,n] for i,j in rt)
            m.addConstr(arr[s,n]>=at);m.addConstr(arr[s,n]<=at+H*(1-active[s,n]));m.addConstr(arr[s,n]>=arr[s-1,n]+turn*active[s,n]+travel,name=f'turn31_{s}_{n}');m.addConstr(arr[s,n]<=arr[s-1,n]+H*active[s,n]);m.addConstr(dep[s,n]==arr[s,n]-travel,name=f'dep32_{s}_{n}')
            en=gp.quicksum(E[i,j]*x[i,j,s,n] for i,j in rt);m.addConstr(u[s,n]==u[s-1,n]+charge[s,n]-en,name=f'energy_{s}_{n}');m.addConstr(u[s-1,n]+charge[s,n]<=d['battery_capacity'],name=f'preflight_capacity_{s}_{n}');m.addConstr(charge[s,n]<=d['battery_capacity']*active[s,n])
            if s==1:charge[s,n].UB=0
            else:
                m.addConstr(charge[s,n]<=d['battery_capacity']*gp.quicksum(x[i,j,s,n] for i,j in rt if i in vp));m.addConstr(charge[s,n]<=d['charge_per_minute']*tick*(dep[s,n]-arr[s-1,n]),name=f'charge_rate29_{s}_{n}')
    # Exact parking balance, with source occupancy convention flight ticks (dep,arr].
    park={}
    for n in N:
        cumulative={j:gp.LinExpr(float(j==base[n])) for j in V}
        for t in range(H+1):
            if t:
                for j in V:cumulative[j]+=gp.quicksum(arr_events.get((j,n,t-1),[]))-gp.quicksum(dep_events.get((j,n,t-1),[]))
            for j in V:
                park[j,n,t]=gp.LinExpr(cumulative[j]);m.addConstr(park[j,n,t]>=0);m.addConstr(park[j,n,t]<=1)
    for j in V:
        for t in range(H+1):m.addConstr(gp.quicksum(park[j,n,t] for n in N)<=d['pad_capacity'][str(j)],name=f'pad42_43_{j}_{t}')
    for (i,j,t),items in corridor.items():m.addConstr(gp.quicksum(items)<=d['corridor_capacity'],name=f'corridor44_{i}_{j}_{t}')
    itineraries={};riders={(s,n):[] for s in M for n in N};serve={a:[] for a in A}
    for a in A:
        p=passengers[a];o=p['op_a'];q=p['dp_a'];request=p['dt_a']/tick;latest=min(p['latest_dep'],p['dt_a']+d['max_wait_minutes'])/tick
        for n in N:
            for s in M:
                if byarc.get((o,q,s,n)):
                    it=m.addVar(vtype=GRB.BINARY,name=f'direct_{a}_{s}_{n}');itineraries[a,s,n,-1]=it;serve[a].append(it);riders[s,n].append((a,it));m.addConstr(it<=x[o,q,s,n]);m.addConstr(arr[s-1,n]<=request+L*(1-it));m.addConstr(dep[s,n]>=request-L*(1-it));m.addConstr(dep[s,n]<=latest+L*(1-it))
                if p['so_a'] and s<S:
                    for h in V:
                        if h in [o,q] or not byarc.get((o,h,s,n)) or not byarc.get((h,q,s+1,n)):continue
                        it=m.addVar(vtype=GRB.BINARY,name=f'stopover_{a}_{s}_{n}_{h}');itineraries[a,s,n,h]=it;serve[a].append(it);riders[s,n].append((a,it));riders[s+1,n].append((a,it));m.addConstr(it<=x[o,h,s,n]);m.addConstr(it<=x[h,q,s+1,n]);m.addConstr(arr[s-1,n]<=request+L*(1-it));m.addConstr(dep[s,n]>=request-L*(1-it));m.addConstr(dep[s,n]<=latest+L*(1-it));m.addConstr(dep[s+1,n]<=arr[s,n]+turn+L*(1-it),name=f'stopover33_{a}_{s}_{n}_{h}')
        m.addConstr(gp.quicksum(serve[a])<=1,name=f'unique_service19_{a}')
    for s,n in riders:
        m.addConstr(gp.quicksum(v for a,v in riders[s,n])<=2,name=f'two_groups8_{s}_{n}');m.addConstr(gp.quicksum(passengers[a]['q_a']*v for a,v in riders[s,n])<=d['seat_capacity'],name=f'seats23_{s}_{n}')
    m.setObjective(gp.quicksum(((p['fs'] if p['so_a'] else p['fd'])+p['p_a'])*gp.quicksum(serve[a])-p['p_a'] for a,p in enumerate(passengers))-gp.quicksum(C[i,j]*x[i,j,s,n] for i,j in rt for s in M for n in N),GRB.MAXIMIZE)
    m.optimize();out={'status':{2:'OPTIMAL',3:'INFEASIBLE',9:'TIME_LIMIT',13:'SUBOPTIMAL'}.get(m.Status,str(m.Status)),'objective_value':None,'best_bound':m.ObjBound if m.Status not in [3,4,5] else None,'solution_count':m.SolCount,'input_passenger_count':len(passengers),'input_vehicle_count':len(N),'original_slot_max':d['route_slots'],'proved_active_slot_bound':bound,'model_slot_count':S,'tick_minutes':tick}
    if not m.SolCount:return out
    flights=[]
    for (i,j,s,n,t),v in launch.items():
        if v.X>.5:flights.append({'vehicle':n,'sequence':s,'origin':i,'destination':j,'departure':t*tick,'arrival':(t+rt[i,j])*tick,'energy':E[i,j],'battery_before_charge':u[s-1,n].X,'charge':charge[s,n].X,'battery_after_flight':u[s,n].X})
    assignments=[]
    for (a,s,n,h),v in itineraries.items():
        if v.X>.5:assignments.append({'passenger':a,'vehicle':n,'first_sequence':s,'intermediate':None if h==-1 else h,'segments':1 if h==-1 else 2})
    peak=0;errs=[]
    for c in m.getConstrs():
        value=m.getRow(c).getValue();e=abs(value-c.RHS) if c.Sense=='=' else max(0,value-c.RHS) if c.Sense=='<' else max(0,c.RHS-value);peak=max(peak,e)
        if e>1e-5:errs.append([c.ConstrName,e])
    for v in m.getVars():
        e=max(0,v.LB-v.X,v.X-v.UB,abs(v.X-round(v.X)) if v.VType!='C' else 0);peak=max(peak,e)
        if e>1e-5:errs.append([v.VarName,e])
    biz=[];selected={(f['vehicle'],f['sequence']):f for f in flights};assigned={a['passenger']:a for a in assignments};maxpad={str(j):0 for j in V};maxcorr=0
    for n in N:
        ff=sorted([f for f in flights if f['vehicle']==n],key=lambda f:f['sequence']);location=base[n];last=0;battery=d['battery_capacity']
        for f in ff:
            if f['origin']!=location or f['departure']+1e-6<last+d['turnaround_minutes']:biz.append(['route_or_turn',n,f['sequence']])
            if f['charge']>1e-6 and (location not in vp or f['sequence']==1):biz.append(['charging_site',n,f['sequence']])
            if f['charge']>d['charge_per_minute']*(f['departure']-last)+1e-5 or battery+f['charge']>d['battery_capacity']+1e-5:biz.append(['charging_limit',n,f['sequence']])
            battery+=f['charge']-f['energy']
            if battery<d['minimum_battery']-1e-5 or abs(battery-f['battery_after_flight'])>1e-5:biz.append(['battery',n,f['sequence']])
            group=[a for a in assignments if a['vehicle']==n and a['first_sequence']<=f['sequence']<a['first_sequence']+a['segments']]
            if len(group)>2 or sum(passengers[a['passenger']]['q_a'] for a in group)>d['seat_capacity']:biz.append(['seat_capacity',n,f['sequence']])
            location=f['destination'];last=f['arrival']
        if not ff or location!=base[n] or last>d['horizon_minutes']+1e-6:biz.append(['return_or_horizon',n])
    for a,q in assigned.items():
        p=passengers[a];first=selected[q['vehicle'],q['first_sequence']];last=selected[q['vehicle'],q['first_sequence']+q['segments']-1];prior=0 if q['first_sequence']==1 else selected[q['vehicle'],q['first_sequence']-1]['arrival']
        if first['origin']!=p['op_a'] or last['destination']!=p['dp_a'] or prior>p['dt_a']+1e-6 or first['departure']<p['dt_a']-1e-6 or first['departure']>min(p['latest_dep'],p['dt_a']+d['max_wait_minutes'])+1e-6:biz.append(['passenger_path_or_time',a])
        if q['segments']==2 and (not p['so_a'] or abs(last['departure']-first['arrival']-d['turnaround_minutes'])>1e-6):biz.append(['stopover',a])
    for tt in range(H+1):
        tm=tt*tick;pads={j:0 for j in V};air={}
        for n in N:
            ff=sorted([f for f in flights if f['vehicle']==n],key=lambda f:f['sequence']);flying=[f for f in ff if f['departure']+1e-7<tm<=f['arrival']+1e-7]
            if len(flying)>1:biz.append(['overlapping_flights',n,tm])
            if flying:
                f=flying[0];key=f['origin'],f['destination'];air[key]=air.get(key,0)+1
            else:
                completed=[f for f in ff if f['arrival']<tm-1e-7];loc=completed[-1]['destination'] if completed else base[n];pads[loc]+=1
        for j,num in pads.items():
            maxpad[str(j)]=max(maxpad[str(j)],num)
            if num>d['pad_capacity'][str(j)]:biz.append(['pad',j,tm,num])
        if air:maxcorr=max(maxcorr,max(air.values()))
        if any(v>d['corridor_capacity'] for v in air.values()):biz.append(['corridor',tm])
    obj=sum((p['fs'] if p['so_a'] else p['fd']) if a in assigned else -p['p_a'] for a,p in enumerate(passengers))-sum(C[f['origin'],f['destination']] for f in flights)
    out.update(objective_value=m.ObjVal,best_bound=m.ObjBound,mip_gap=m.MIPGap,flight_schedule=flights,passenger_assignments=assignments,unserved_passengers=[a for a in A if a not in assigned],validation={'passed':not errs and not biz and abs(obj-m.ObjVal)<1e-5,'max_residual':peak,'row_errors':errs[:20],'business_errors':biz[:30],'independent_objective':obj,'objective_error':abs(obj-m.ObjVal),'max_parked_by_node':maxpad,'max_corridor_occupancy':maxcorr,'all_original_requests_accounted_for':len(assigned)+len([a for a in A if a not in assigned])==len(passengers)})
    complete_check=_validation.audit_gurobi_model(m)
    out['validation']['coded_model']=complete_check
    out['validation']['passed']=out['validation']['passed'] and complete_check['passed']
    out['decision_values']={v.VarName:v.X for v in m.getVars()}
    if not out['validation']['passed']:out['status']='validation_failed'
    return out
