import math
import time
import numpy as np
from scipy import sparse


def clock_data(d):
    v=d['nodes'];fleet=d['vehicles'];base=d['base'][0];tick=d['tick_minutes'];H=round(d['horizon_minutes']/tick);turn=round(d['turnaround_minutes']/tick)
    rt={(i,j):round(d['flight_minutes'][f'{i}_{j}']/tick) for i in v for j in v if i!=j}
    assert all(x==base for x in d['base']) and d['pad_capacity'][str(base)]>=len(fleet)
    assert min(d['route_slots'],H//(turn+min(rt.values())))==2 and all(p['op_a']!=p['dp_a'] for p in d['passengers'])
    buckets=[]
    for n in fleet:
        for s in (1,2):
            for i,j in rt:
                if (s==1 and i!=base) or (s==2 and j!=base):continue
                low=s*turn+(s-1)*min(rt.values());high=H-rt[i,j]-(turn+min(rt.values()) if j!=base else 0)
                if low<=high:buckets.append((i,j,s,n,low,high))
    index={(i,j,s,n) for i,j,s,n,_,_ in buckets}
    tickets=[(a,s,n) for a,p in enumerate(d['passengers']) for n in fleet for s in (1,2) if (p['op_a'],p['dp_a'],s,n) in index]
    return base,H,turn,rt,buckets,tickets


def clock_counts(d):
    base,H,turn,rt,buckets,tickets=clock_data(d);V=len(d['nodes']);N=len(d['vehicles']);corridors={}
    for i,j,s,n,lo,hi in buckets:
        span=(lo+1,hi+rt[i,j]);old=corridors.setdefault((i,j),span)
        assert old==span
    flights=sum(hi-lo+1 for i,j,s,n,lo,hi in buckets)
    rows=N*(23+V)+4*N+len(d['passengers'])+4*len(tickets)+(H+1)*V*(2*N+1)+sum(b-a+1 for a,b in corridors.values())
    return dict(variables=flights+11*N+len(tickets),constraints=rows,flight_departure_choices=flights)


def refine_clock(raw,reference,seed,factor=None):
    d=raw['completed_model_data'];old=d['tick_minutes'];n=1
    if factor is None:
        def count(k):
            d['tick_minutes']=old/k
            return clock_counts(d)['variables']
        while count(n)<1_000_000:n*=2
        low=max(1,n//2);high=n
        while low<high:
            mid=(low+high)//2
            if count(mid)<1_000_000:low=mid+1
            else:high=mid
        factor=low
    d['tick_minutes']=old/factor
    # A newly clocked request retains its OD, party size and fare. Its original
    # rejection leaves the archived service plan feasible on the finer grid.
    skipped=reference['unserved_passengers']
    for a in skipped:
        p=d['passengers'][a];step=d['tick_minutes'];delta=((seed+a)%max(1,factor//2)+1)*step
        if p['dt_a']+delta<p['latest_dep']:p['dt_a']=round(p['dt_a']+delta,10)
        if isinstance(raw.get('A'),list) and a<len(raw['A']) and isinstance(raw['A'][a],dict) and 'dt_a' in raw['A'][a]:raw['A'][a]['dt_a']=p['dt_a']
    raw['passenger_clock']={'encoding':'event_intervals_v1','prior_tick_minutes':old,'subdivisions':factor}
    return factor


def clock_names(d):
    base,H,turn,rt,buckets,tickets=clock_data(d)
    for i,j,s,n,lo,hi in buckets:
        prefix=f'flight_{i}_{j}_{s}_{n}_'
        for t in range(lo,hi+1):yield prefix+str(t)
    for family in ('arrival','departure','battery','charge'):
        for s in (range(1,3) if family=='charge' else range(3)):
            for n in d['vehicles']:yield f'{family}[{s},{n}]'
    for a,s,n in tickets:yield f'direct_{a}_{s}_{n}'


def replay_clock(d,values):
    base,H,turn,rt,buckets,tickets=clock_data(d);keys=set();selected={};N=d['vehicles'];V=d['nodes'];pax=d['passengers'];tick=d['tick_minutes'];peak=0.;fail=[]
    def residual(x,label):
        nonlocal peak
        peak=max(peak,float(x))
        if x>1.e-5 and len(fail)<12:fail.append(label)
    def finite(it):
        if type(it) not in (int,float) or not math.isfinite(it):raise ValueError('Non-finite or nonnumeric decision')
        return it
    def read(name):
        keys.add(name);return finite(values[name])
    for i,j,s,n,lo,hi in buckets:
        prefix=f'flight_{i}_{j}_{s}_{n}_'
        for t in range(lo,hi+1):
            x=finite(values[prefix+str(t)])
            if x==0:continue
            residual(max(-x,x-1,abs(x-round(x))),'departure binary')
            if x>.5:
                if (s,n) in selected:raise ValueError('Multiple departures in the same slot')
                selected[s,n]=(i,j,t,t+rt[i,j])
    if len(selected)!=2*len(N):raise ValueError('Each active vehicle must depart once and return once')
    family={f:{(s,n):read(f'{f}[{s},{n}]') for s in (range(1,3) if f=='charge' else range(3)) for n in N} for f in ('arrival','departure','battery','charge')}
    ar,dep,b,ch=(family[f] for f in ('arrival','departure','battery','charge'));cap=d['battery_capacity'];minimum=d['minimum_battery'];intervals={};legs=[]
    def interval(k,left,right,limit):
        ev=intervals.setdefault(k,({},limit))[0];ev[left]=ev.get(left,0)+1;ev[right]=ev.get(right,0)-1
    for n in N:
        residual(max(abs(ar[0,n]),abs(dep[0,n]),abs(b[0,n]-cap)),'initial state')
        for s in (1,2):
            i,j,t,u=selected[s,n];e=d['energy'][f'{i}_{j}'];q=ch[s,n]
            if s==2 and selected[1,n][1]!=i:raise ValueError('Route continuity')
            residual(max(abs(ar[s,n]-u),abs(dep[s,n]-t),ar[s-1,n]+turn-t,u-H),'departure, arrival or turnaround')
            residual(max(abs(b[s,n]-(b[s-1,n]+q-e)),b[s-1,n]+q-cap,minimum-b[s,n],b[s,n]-cap,-q,q-cap),'battery or charging capacity')
            residual(q if s==1 or i not in d['vertiports'] else q-d['charge_per_minute']*tick*(t-ar[s-1,n]),'charging site or rate')
            interval(('corridor',i,j),t,u,d['corridor_capacity'])
            if s==2:interval(('pad',i),selected[1,n][3],t,d['pad_capacity'][str(i)])
            legs.append(dict(vehicle=n,sequence=s,origin=i,destination=j,departure=t*tick,arrival=u*tick,energy=e,battery_before_charge=b[s-1,n],charge=q,battery_after_flight=b[s,n]))
    for k,(events,limit) in intervals.items():
        num=0
        for t in sorted(events):
            num+=events[t];residual(max(num-limit,-num),'resource '+str(k))
    assigned={};counts={};seats={};it=[]
    for a,s,n in tickets:
        val=read(f'direct_{a}_{s}_{n}');residual(max(-val,val-1,abs(val-round(val))),'passenger binary')
        if val<=.5:continue
        if a in assigned:raise ValueError('Passenger assigned twice')
        p=pax[a];i,j,t,u=selected[s,n]
        if (i,j)!=(p['op_a'],p['dp_a']):raise ValueError('Passenger origin/destination')
        residual(max(ar[s-1,n]-p['dt_a']/tick,p['dt_a']/tick-t,t-min(p['latest_dep'],p['dt_a']+d['max_wait_minutes'])/tick),'passenger time')
        key=(s,n);counts[key]=counts.get(key,0)+1;seats[key]=seats.get(key,0)+p['q_a'];assigned[a]=key
        residual(max(counts[key]-2,seats[key]-d['seat_capacity']),'number of parties or seats')
        it.append(dict(passenger=a,vehicle=n,first_sequence=s,intermediate=None,segments=1))
    if len(values)!=clock_counts(d)['variables']:raise ValueError('Unexpected number of original variables')
    obj=sum((p['fs'] if p['so_a'] else p['fd']) if a in assigned else -p['p_a'] for a,p in enumerate(pax))-sum(d['cost'][f'{i}_{j}'] for i,j,t,u in selected.values())
    return {'passed':not fail,'max_residual':peak,'violations':fail,'objective_recomputed':obj},legs,it


def check_submission(raw,sub,ctx=None):
    try:
        d=raw['completed_model_data'];key=next((k for k in ('decision_values','variables','variable_values') if k in sub),'decision_values');values=sub[key]
        if ctx and (not isinstance(values,dict) or ctx.get('name_map',{}).get('variables') or next(clock_names(d)) not in values):
            from field_alignment import align_variable_values
            names=list(clock_names(d));values=align_variable_values(ctx,names,values,key)
            if not isinstance(values,dict):values=dict(zip(names,values,strict=True))
        check,_,_=replay_clock(d,values)
        if 'objective_value' in sub:
            obj=sub['objective_value']
            if not math.isfinite(obj) or abs(check['objective_recomputed']-obj)>1e-5:raise ValueError('Fare and trip cost objective disagrees')
        if ctx and ctx.get('export_values'):ctx['exported_values']=values
        return check
    except (KeyError,ValueError,TypeError,OverflowError,IndexError) as ex:return {'passed':False,'violation':str(ex)}

def solve_clock(raw,reference=None,budget=3600):
    import gurobipy as gp
    from gurobipy import GRB
    d=raw['completed_model_data'];base,H,turn,rt,buckets,tickets=clock_data(d);v=d['nodes'];N=d['vehicles'];pax=d['passengers'];tick=d['tick_minutes'];J=[j for j in v if j!=base];deadline=time.monotonic()+budget
    m=gp.Model('commercial passenger scheduling with shared pads and corridors')
    m.Params.OutputFlag=0;m.Params.Threads=2;m.Params.IntFeasTol=1e-9;m.Params.FeasibilityTol=1e-8;m.Params.MIPGap=1e-9
    x=m.addVars(J,N,vtype=GRB.BINARY,name='via');dep=m.addVars([1,2],N,vtype=GRB.INTEGER,lb=0,ub=H,name='dep');arr=m.addVars([1,2],N,lb=0,ub=H,name='arr')
    take=m.addVars(tickets,vtype=GRB.BINARY,name='rider');charge=m.addVars(N,lb=0,ub=d['battery_capacity'],name='charge')
    for n in N:
        m.addConstr(x.sum('*',n)==1)
        m.addConstr(dep[1,n]>=turn);m.addConstr(dep[2,n]>=arr[1,n]+turn)
        m.addConstr(arr[1,n]==dep[1,n]+gp.quicksum(rt[base,j]*x[j,n] for j in J))
        m.addConstr(arr[2,n]==dep[2,n]+gp.quicksum(rt[j,base]*x[j,n] for j in J))
        energy1=gp.quicksum(d['energy'][f'{base}_{j}']*x[j,n] for j in J)
        energy2=gp.quicksum(d['energy'][f'{j}_{base}']*x[j,n] for j in J)
        usable=d['battery_capacity']-d['minimum_battery']
        m.addConstr(energy1<=usable);m.addConstr(charge[n]<=energy1)
        m.addConstr(energy1+energy2-charge[n]<=usable)
        m.addConstr(charge[n]<=d['battery_capacity']*gp.quicksum(x[j,n] for j in J if j in d['vertiports']))
        m.addConstr(charge[n]<=d['charge_per_minute']*tick*(dep[2,n]-arr[1,n]))
    for j in J:
        for label,cap,starts,ends in [('out',d['corridor_capacity'],dep.select(1,'*'),arr.select(1,'*')),
                                       ('in',d['corridor_capacity'],dep.select(2,'*'),arr.select(2,'*')),
                                       ('pad',d['pad_capacity'][str(j)],arr.select(1,'*'),dep.select(2,'*'))]:
            if cap>=len(N):continue
            chosen=m.addVars(N,range(cap),vtype=GRB.BINARY,name=f'{label}_{j}_lane')
            for h,n in enumerate(N):
                m.addConstr(chosen.sum(n,'*')==x[j,n])
                for q,other in enumerate(N[:h]):
                    first=m.addVar(vtype=GRB.BINARY)
                    for lane in range(cap):
                        unused=2-chosen[n,lane]-chosen[other,lane]
                        m.addConstr(ends[h]<=starts[q]+H*(1-first+unused))
                        m.addConstr(ends[q]<=starts[h]+H*(first+unused))
    for a,s,n in tickets:
        p=pax[a];j=p['dp_a'] if s==1 else p['op_a'];pick=take[a,s,n];requested=p['dt_a']/tick
        m.addConstr(pick<=x[j,n]);m.addConstr(dep[s,n]>=math.ceil(requested-1e-7)-H*(1-pick))
        m.addConstr(dep[s,n]<=math.floor(min(p['latest_dep'],p['dt_a']+d['max_wait_minutes'])/tick+1e-7)+H*(1-pick))
        if s==2:m.addConstr(arr[1,n]<=math.floor(requested+1e-7)+H*(1-pick))
    for a,p in enumerate(pax):m.addConstr(take.sum(a,'*','*')<=1)
    for n in N:
        for s in (1,2):
            m.addConstr(take.sum('*',s,n)<=2)
            m.addConstr(gp.quicksum(pax[a]['q_a']*take[a,l,k] for a,l,k in tickets if (l,k)==(s,n))<=d['seat_capacity'])
    revenue=gp.quicksum(((pax[a]['fs'] if pax[a]['so_a'] else pax[a]['fd'])+pax[a]['p_a'])*take[a,s,n] for a,s,n in tickets)-sum(p['p_a'] for p in pax)
    m.setObjective(revenue-gp.quicksum((d['cost'][f'{base}_{j}']+d['cost'][f'{j}_{base}'])*x[j,n] for j in J for n in N),GRB.MAXIMIZE)
    if reference:
        for f in reference['flight_schedule']:
            s,n=f['sequence'],f['vehicle'];dep[s,n].Start=round(f['departure']/tick)
            if s==1:
                for j in J:x[j,n].Start=int(j==f['destination'])
            else:charge[n].Start=f['charge']
        picked={(p['passenger'],p['first_sequence'],p['vehicle']) for p in reference['passenger_assignments']}
        for key,var in take.items():var.Start=int(key in picked)
    m.Params.TimeLimit=max(.01,deadline-time.monotonic()-2)
    m.optimize()
    if not m.SolCount:raise ValueError('The shared-resource scheduling solve has no incumbent')
    compact={'variables':m.NumVars,'constraints':m.NumConstrs,'upper_bound':m.ObjBound,'objective':m.ObjVal,'status':m.Status,'seconds':m.Runtime}
    dests={n:max(J,key=lambda j:x[j,n].X) for n in N};departures={key:round(var.X) for key,var in dep.items()};before=m.getVars()
    for var in before:var.Start=var.X
    counts=clock_counts(d);total=counts['flight_departure_choices'];locations=np.arange(total,dtype=np.int32);row_group=np.empty(total,dtype=np.int32);row_time=np.empty(total,dtype=np.int32);clock=np.empty(total,dtype=float);start=np.zeros(total)
    cursor=0;rhs=[];departure_keys=list(dep.keys());ids={key:i for i,key in enumerate(departure_keys)};g=len(buckets)
    for group,(i,j,s,n,lo,hi) in enumerate(buckets):
        size=hi-lo+1;ix=slice(cursor,cursor+size);row_group[ix]=group;row_time[ix]=g+ids[s,n];clock[ix]=np.arange(lo,hi+1)/H
        via=j if s==1 else i;rhs.append(x[via,n])
        if via==dests[n]:start[cursor+departures[s,n]-lo]=1
        cursor+=size
    flights=m.addMVar(total,vtype=GRB.BINARY,name='launch');flights.Start=start
    matrix=sparse.coo_matrix((np.concatenate((np.ones(total),clock)),(np.concatenate((row_group,row_time)),np.concatenate((locations,locations)))),shape=(g+len(dep),total)).tocsr()
    scaled_dep=m.addVars(departure_keys,lb=0,ub=1,name='departure_fraction')
    for key,z in scaled_dep.items():m.addConstr(H*z==dep[key]);z.Start=departures[key]/H
    m.addConstr(matrix@flights==gp.MVar.fromlist(rhs+[scaled_dep[k] for k in departure_keys]))
    del matrix,clock,start,locations,row_time,row_group
    m.update();m.Params.BestObjStop=compact['objective']-1e-7;m.Params.TimeLimit=max(.01,deadline-time.monotonic()-2)
    m.optimize()
    if not m.SolCount:raise ValueError('No feasible full dispatch with all departure variables')
    active=np.rint(flights.X).astype('int8');cost=m.ObjVal;point={};cursor=0
    for i,j,s,n,lo,hi in buckets:
        name=f'flight_{i}_{j}_{s}_{n}_';size=hi-lo+1;point.update((name+str(t),int(z)) for t,z in zip(range(lo,hi+1),active[cursor:cursor+size]));cursor+=size
    for n in N:
        j=max(J,key=lambda q:x[q,n].X);a=round(dep[1,n].X);b=round(dep[2,n].X);cap=d['battery_capacity'];e=d['energy'][f'{base}_{j}'];e2=d['energy'][f'{j}_{base}'];q=charge[n].X
        for tag,seq in [('arrival',(0,a+rt[base,j],b+rt[j,base])),('departure',(0,a,b)),('battery',(cap,cap-e,cap-e+q-e2))]:
            for s,value in enumerate(seq):point[f'{tag}[{s},{n}]']=value
        point[f'charge[1,{n}]']=0;point[f'charge[2,{n}]']=q
    for (a,s,n),var in take.items():point[f'direct_{a}_{s}_{n}']=round(var.X)
    test,legs,it=replay_clock(d,point)
    if not test['passed'] or abs(test['objective_recomputed']-cost)>1e-5:raise ValueError(test)
    bound=min(m.ObjBound,compact['upper_bound']);optimal=abs(bound-cost)<=1e-7+1e-9*abs(cost)
    solution=dict(status='optimal' if optimal else 'feasible_not_proven_optimal',objective_value=cost,best_bound=bound,native_status=int(m.Status),native_seconds=float(m.Runtime),
                  decision_values=point,flight_schedule=legs,passenger_assignments=it,validation=test,solver_metadata={'actual_counts':{'variables':m.NumVars,'constraints':m.NumConstrs},'source_model':counts,'compact_model':compact})
    m.dispose();return solution
