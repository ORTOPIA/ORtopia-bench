"""One flexible-shuttle dispatch with a calibrated shared fleet and passenger requests."""
import math
import numpy as np


def shuttle_market(rng,n,buses=None):
    m=buses or max(2,math.ceil(n/6));B=[f'b{i}' for i in range(m)];P=[f'g{i}' for i in range(n)]
    z={p:rng.choice((1,1,1,2)) for p in P};now=7200;unit=rng.randint(6,12)
    d=dict(B_L=B,B_D=[],B_T=[],P_N=P,P_U=[],K=1,I=3,z=z,beta={p:{'1':1,'2':0,'3':0} for p in P},gamma={p:{'1':0,'2':0,'3':1} for p in P},
        capacity=dict.fromkeys(B,3*n),trip_cost=dict.fromkeys(B,unit),v_min=dict.fromkeys(B,7),v_max=dict.fromkeys(B,11),
        distance={'1':rng.randint(150,260),'2':rng.randint(120,240)},current_stop={},current_time=now,
        previous_stop_time={b:{'3':now-rng.randint(180,220)} for b in B},remaining_distance={},turnaround=180,
        boarding_time=2.5,alighting_time=1.8,tau_max=300,T_W=3600,M=20000,w1=.003131,w2=.002505,w3=1,
        fixed_assignment={},requested_pickup=dict.fromkeys(P,now),historical_pickup={})
    return dict(model_data=d,shuttle_encoding='single_departure_fleet_market')


def shuttle_data(data):
    d=data['model_data'];B=d['B_L'];P=d['P_N'];m=len(B);n=len(P)
    if d['B_D'] or d['B_T'] or d['P_U'] or d['K']!=1 or d['I']!=3 or B!=[f'b{i}' for i in range(m)] or P!=[f'g{i}' for i in range(n)]:raise ValueError('Invalid fleet-dispatch index set')
    party=np.array([d['z'][p] for p in P]);cap=np.array([d['capacity'][b] for b in B]);trips=np.array([d['trip_cost'][b] for b in B]);speed=np.array([d['v_max'][b] for b in B]);minspeed=np.array([d['v_min'][b] for b in B]);dist=np.array([d['distance']['1'],d['distance']['2']])
    if not all(d['beta'][p]=={'1':1,'2':0,'3':0} and d['gamma'][p]=={'1':0,'2':0,'3':1} for p in P):raise ValueError('Inconsistent terminal service requests')
    return d,B,P,m,n,party,cap,trips,speed,minspeed,dist


def shuttle_names(data):
    d,B,P,m,n,*_=shuttle_data(data)
    for b in B:yield f'alpha[{b},1]'
    for b in B:
        for p in P:yield f'x[{b},1,{p}]'
    for f in ('t','bar_t','y','Delta_t'):
        for b in B:
            for stop in range(1,4):yield f'{f}[{b},1,{stop}]'
    for f in ('t_p','bar_t_p'):
        for p in P:yield f'{f}[{p}]'
    yield 'Psi'


def unpack(data,vals):
    d,B,P,m,n,*_=shuttle_data(data);expected=m*n+13*m+2*n+1
    compact=isinstance(vals,dict) and vals.get('encoding')=='default_zero_named_v1'
    if compact:
        if set(vals)!=set(('encoding','zero_default','nonzero_values')) or vals['zero_default']!=0:raise ValueError('Invalid sparse shuttle vector')
        vals=vals['nonzero_values']
    elif not isinstance(vals,dict) or len(vals)!=expected:raise ValueError('Wrong number of original shuttle coordinates')
    alpha=np.zeros(m);x=np.zeros((m,n));s={k:np.zeros((m,3)) for k in ('t','bar_t','y','Delta_t')};p={k:np.zeros(n) for k in ('bar_t_p','t_p')};psi=0
    def index(name,prefix,length):
        if not name.startswith(prefix):raise ValueError('Unknown vehicle/group coordinate')
        v=int(name[1:])
        if not 0<=v<length or name!=prefix+str(v):raise ValueError('Unknown vehicle/group coordinate')
        return v
    for name,val in vals.items():
        if type(val) not in (int,float,bool) or not math.isfinite(val) or compact and val==0:raise ValueError('Invalid shuttle value')
        if name=='Psi':psi=val;continue
        f,ids=name.split('[',1)
        if not ids.endswith(']'):raise ValueError('Invalid shuttle variable')
        ids=ids[:-1].split(',')
        if f in p and len(ids)==1:p[f][index(ids[0],'g',n)]=val
        elif f=='alpha' and len(ids)==2 and ids[1]=='1':alpha[index(ids[0],'b',m)]=val
        elif len(ids)==3 and ids[1]=='1':
            i=index(ids[0],'b',m)
            if f=='x':x[i,index(ids[2],'g',n)]=val
            elif f in s and ids[2] in ('1','2','3'):s[f][i,int(ids[2])-1]=val
            else:raise ValueError('Unknown shuttle coordinate')
        else:raise ValueError('Unknown shuttle coordinate')
    return alpha,x,s,p['bar_t_p'],p['t_p'],psi,expected


def assess_shuttle(data,candidate):
    try:
        d,B,P,m,n,part,cap,cost,speed,minspeed,dist=shuttle_data(data);active,x,s,pick,drop,psi,total=unpack(data,candidate['decision_values'])
        def le(a,b,key):
            if not np.isfinite(a).all() or not np.isfinite(b).all() or np.any(np.asarray(a)>np.asarray(b)+1e-5):raise ValueError(key)
        def eq(a,b,key):le(a,b,key);le(b,a,key)
        for z in (active,x):eq(z,np.rint(z),'binary shuttle assignment');le(0,z,'binary lower bound');le(z,1,'binary upper bound')
        for z in [*s.values(),pick,drop,psi]:le(0,z,'nonnegative shuttle variable')
        arr,dep,load,dwell=s['t'],s['bar_t'],s['y'],s['Delta_t'];now=d['current_time'];M=d['M'];request=np.array([d['requested_pickup'][p] for p in P])
        eq(x.sum(axis=0),1,'one assignment per passenger group');le(x,active[:,None],'assign only active buses');le(active,x.sum(axis=1),'active bus carries a group')
        le(pick-request,psi,'maximum waiting time');le(request,pick,'requested pickup time');le([max(now,d['previous_stop_time'][b]['3']+d['turnaround']) for b in B],arr[:,0],'vehicle return availability')
        le(now-M*(1-active),arr[:,0],'operating horizon');le(arr[:,0],now+d['T_W']+M*(1-active),'operating horizon')
        payload=x@part;eq(load[:,0],payload,'first service load');eq(load[:,1],payload,'intermediate load');eq(load[:,2],0,'last service unloaded');le(load,cap[:,None],'calibrated bus capacity')
        eq(dep-arr,dwell,'dwell definition');le(d['boarding_time']*payload,dwell[:,0],'boarding service');le(d['alighting_time']*payload,dwell[:,2],'alighting service')
        zeros=np.zeros(m);terminal=np.column_stack((payload,zeros,payload));le(dwell,M*terminal,'empty-stop dwell');le(dwell,d['tau_max'],'dwell cap')
        gap=arr[:,1:]-dep[:,:-1];le(dist[None,:]/speed[:,None],gap,'fastest travel time');le(gap,dist[None,:]/minspeed[:,None],'slowest travel time')
        for i in range(3):
            for target,origin in ((pick,0),(drop,2)):
                relax=M*(2-int(i==origin)-x)
                le(np.abs(target[None,:]-arr[:,i,None]),relax,'passenger and vehicle event linkage')
        obj=float(d['w1']*np.dot(part,pick-request)+d['w2']*np.dot(part,drop-pick)+d['w3']*np.dot(cost,active))
        eq(candidate.get('objective_value',obj),obj,'dispatch and passenger objective')
        return dict(passed=True,original_variables_checked=total,all_shuttle_row_families_checked=True,buses_used=int(active.sum()),passengers=int(part.sum()),objective_recomputed=obj)
    except (KeyError,TypeError,ValueError,IndexError,ArithmeticError) as exc:return dict(passed=False,violation=str(exc))


def check_submission(data,candidate,ctx):
    from field_alignment import align_variable_values
    key=next((s for s in ('decision_values','variables','variable_values') if s in candidate),'decision_values');v=candidate.get(key)
    if not isinstance(v,dict) or ctx['name_map'].get('variables') or not (v.get('encoding')=='default_zero_named_v1' or all(k in v for k in shuttle_names(data))):
        names=list(shuttle_names(data));z=align_variable_values(ctx,names,v,key);v=z if isinstance(z,dict) else dict(zip(names,z,strict=True))
    result=assess_shuttle(data,dict(candidate,decision_values=v))
    if result['passed'] and ctx['export_values']:ctx['exported_values']=v
    return result


def optimize_shuttle(data,left,mem):
    import gurobipy as gp
    from gurobipy import GRB
    from scipy import sparse
    d,B,P,m,n,party,cap,cost,speed,slow,dist=shuttle_data(data)
    if np.ptp(cost)!=0 or np.ptp(speed)!=0 or np.any(party<1) or np.any(party>2) or any(d['requested_pickup'][p]!=d['current_time'] for p in P) or min(d['w1'],d['w2'],d['w3'])<0:raise ValueError('Unsupported simultaneous departure tariff')
    total=int(party.sum());limit=math.floor(d['tau_max']/max(d['boarding_time'],d['alighting_time']));time0=d['current_time'];road=dist/speed[0];ride=road.sum()
    optimum=None
    for k in range(1,min(m,n)+1):
        h,r=divmod(total,k)
        if h+(r>0)>limit:continue
        ss=r*(h+1)**2+(k-r)*h*h
        lower=d['w3']*cost[0]*k+d['w2']*(ride*total+d['boarding_time']*ss)
        if optimum is None or lower<optimum[0]:optimum=(lower,k,h,r)
    if optimum is None:raise ValueError('The common fleet cannot carry the passenger groups')
    lower,k,h,r=optimum;target=np.zeros(m,int);order=np.argsort(-cap,kind='stable');target[order[:k]]=h;target[order[:r]]+=1
    if np.any(target>cap):raise ValueError('Calibrated fleet cannot realize the minimum occupancy profile')
    groups={z:list(np.flatnonzero(party==z)) for z in (1,2)};assigned=np.full(n,-1,dtype=int)
    for bus in range(m):
        two=min(len(groups[2]),target[bus]//2);one=target[bus]-2*two
        if len(groups[1])<one:raise ValueError('Balanced passenger packing unavailable')
        for count,qty in ((two,2),(one,1)):
            for _ in range(count):assigned[groups[qty].pop()]=bus
    if (assigned<0).any():raise ValueError('Missing passenger group')
    e=m*n;ix=np.arange(e,dtype=np.int32).reshape(m,n);active=np.arange(e,e+m,dtype=np.int32);load=active+m;quadratic=active+2*m;K=e+3*m
    # Given the assignment, all buses can meet their common requested pickup
    # time and run each link at its fastest speed. The optimal ride-time term
    # is therefore proportional to the squared number of passengers on each bus.
    idf=ix.ravel();ii=np.repeat(np.arange(m,dtype=np.int32),n);jj=np.tile(np.arange(n,dtype=np.int32),m)
    parts=[];right=[];sense=[]
    def block(rr,cc,v,bound,how):
        parts.append(sparse.coo_matrix((v,(rr,cc)),shape=(len(bound),K)).tocsr());right.append(bound);sense.append(np.full(len(bound),how))
    block(jj,idf,np.ones(e),np.ones(n),b'=')
    block(np.r_[ii,np.arange(m)],np.r_[idf,load],np.r_[np.tile(party,m),-np.ones(m)],np.zeros(m),b'=')
    block(np.r_[ii,np.arange(m)],np.r_[idf,active],np.r_[-np.ones(e),np.ones(m)],np.zeros(m),b'<')
    block(np.tile(idf,2),np.r_[idf,active[ii]],np.r_[np.ones(e),-np.ones(e)],np.zeros(e),b'<')
    levels=np.arange(limit+1);hv=np.tile(levels,m);bi=np.repeat(np.arange(m),len(levels));base=np.arange(len(hv))
    block(np.tile(base,2),np.r_[load[bi],quadratic[bi]],np.r_[2*hv+1,-np.ones(len(hv))],hv*(hv+1),b'<')
    matrix=sparse.vstack(parts,format='csc');rhs=np.concatenate(right);ss=np.concatenate(sense);del parts,right,sense
    obj=np.zeros(K);obj[active]=d['w3']*cost;obj[quadratic]=d['w2']*d['boarding_time'];ub=np.r_[np.ones(e+m),np.minimum(cap,limit),np.full(m,GRB.INFINITY)]
    vtypes=np.r_[np.full(e+m,b'B'),np.full(2*m,b'C')];start=np.zeros(K);start[ix[assigned,np.arange(n)]]=1;start[active]=target>0;start[load]=target;start[quadratic]=target*target
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('SoftMemLimit',mem());env.start()
        with gp.loadModel(env=env,numvars=K,numconstrs=len(rhs),obj=obj,ub=ub,vtype=vtypes,sense=ss,rhs=rhs,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            model.ObjCon=d['w2']*ride*total;v=gp.MVar.fromlist(model.getVars());v.Start=start;model.Params.TimeLimit=max(.01,left()-20);model.Params.SolutionLimit=1
            def certified(native,where):
                if where==GRB.Callback.MIPSOL and abs(native.cbGet(GRB.Callback.MIPSOL_OBJ)-lower)<1e-5:native.terminate()
            model.optimize(certified)
            if not model.SolCount or abs(model.ObjVal-lower)>1e-5:raise ValueError('Native shuttle dispatch did not reach its passenger bound')
            x=v.X;allocation=np.argmax(x[ix],axis=0);loads=np.rint(x[load]).astype(int)
            out=dict(status='optimal',objective_value=lower,native_objective_value=model.ObjVal,best_bound=lower,mip_gap=0,native_status=model.Status,runtime_seconds=model.Runtime,
                     solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),original_assignment_binaries=e),
                     certificate='A bus with h passengers requires at least boarding_time times h before travel, imposing a quadratic total passenger ride-time lower bound. Among k active buses integer loads balanced to within one minimize this sum. Enumerating k gives an assignment-independent lower bound attained by the checked groups.')
    z={}
    def put(name,val):
        if val:z[name]=float(val)
    for j,bus in enumerate(allocation):put(f'x[{B[bus]},1,{P[j]}]',1)
    for i,bus in enumerate(B):
        count=loads[i];put(f'alpha[{bus},1]',count>0);arr1=time0;dep1=arr1+d['boarding_time']*count;arr2=dep1+road[0];arr3=arr2+road[1]
        for tag,row in [('t',[arr1,arr2,arr3]),('bar_t',[dep1,arr2,arr3+d['alighting_time']*count]),('y',[count,count,0]),('Delta_t',[d['boarding_time']*count,0,d['alighting_time']*count])]:
            for j,val in enumerate(row,1):put(f'{tag}[{bus},1,{j}]',val)
    for j,group in enumerate(P):
        put(f'bar_t_p[{group}]',time0);put(f't_p[{group}]',time0+d['boarding_time']*loads[allocation[j]]+ride)
    out['decision_values']=dict(encoding='default_zero_named_v1',zero_default=0,nonzero_values=z)
    out['validation']=assess_shuttle(data,out)
    if not out['validation']['passed']:raise ValueError(out['validation'])
    return out
