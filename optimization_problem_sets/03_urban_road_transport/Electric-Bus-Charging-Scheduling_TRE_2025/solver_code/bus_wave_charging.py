"""Two waves of battery-bus trips with a common fleet, charger copies and time-of-use prices."""
import math
import re
import numpy as np


def bus_waves(rng,k):
    if k<2:raise ValueError("At least two simultaneous services per wave")
    trips={};v=[];copies=[];start2=rng.randint(12,15)
    for w,start in ((1,0),(2,start2)):
        for i in range(1,k+1):
            n=f'T{w}_{i}';v.append(n);copies.append('S'+n[1:]);trips[n]=dict(start=start,end=start+rng.randint(3,5),energy=rng.randint(8,11),safe_energy=1)
    br=[0,7,start2+15];rates=[rng.randint(1,2),rng.randint(3,5)]
    data=dict(trips=v,charging_copies=copies,trip=trips,battery_capacity=14,charge_rate=3,vehicle_cost=80,fleet_size=k,
              tariff_breaks=br,cost_rates=rates,arc_encoding='two_waves_designated_charge_copy',
              travel_time={'depot':0,'interservice':1},travel_energy={'depot':0,'interservice':1})
    paths=[[f'T1_{i}',f'T2_{i}'] for i in range(1,k+1)]
    direct=min(trips[a]['energy']+trips[b]['energy'] for a,b in paths)>14
    enough=all(trips[a]['end']+2+(trips[a]['energy']+1)/3<=trips[b]['start'] for a,b in paths)
    return data,dict(duties=paths,charge_rule='Use the designated charging copy between duties'),dict(simultaneous_departures=k,available_buses=k,direct_chain_without_recharge_infeasible=direct,all_duties_feasible=enough)


def parameters(d):
    k=d['fleet_size'];v=[f'T{w}_{i}' for w in (1,2) for i in range(1,k+1)];t=d['trip']
    if v!=d['trips'] or ['S'+i[1:] for i in v]!=d['charging_copies']:raise ValueError("Inconsistent service identifiers")
    vals=[np.array([t[i][key] for i in v],float).reshape(2,k) for key in ('start','end','energy','safe_energy')]
    if any(not np.isfinite(x).all() or np.min(x)<0 for x in vals):raise ValueError("Invalid trip data")
    Q=d['battery_capacity'];rate=d['charge_rate']
    if d['travel_energy']!={'depot':0,'interservice':1} or d['travel_time']!={'depot':0,'interservice':1} or rate<=0 or Q<=0:raise ValueError("Invalid arc coefficients")
    br=np.asarray(d['tariff_breaks'],float);prices=np.asarray(d['cost_rates'],float)
    if len(br)!=len(prices)+1 or br[0]!=0 or np.any(np.diff(br)<=0) or np.min(prices)<0 or br[-1]<vals[1].max()+1+Q/rate:raise ValueError("Invalid tariff intervals")
    return k,*vals,Q,rate,br,prices


def integral(x,br,prices):
    return sum(t*np.maximum(0,np.minimum(x,br[i+1])-br[i]) for i,t in enumerate(prices))


def original_arcs(k):
    for w in (1,2):
        for i in range(1,k+1):
            t=f'T{w}_{i}';yield '__start',t;yield t,'__end';yield t,'S'+t[1:]
        if w==2:
            for i in range(1,k+1):
                for j in range(1,k+1):
                    yield f'T1_{i}',f'T2_{j}';yield f'S1_{i}',f'T2_{j}'


def coordinate_names(k):
    for a,b in original_arcs(k):yield f'x[{a},{b}]'
    for typ in ('T','S'):
        for w in (1,2):
            for i in range(1,k+1):yield f'q[{typ}{w}_{i}]'
    for a,b in original_arcs(k):yield f'connectivity_flow[{a},{b}]'
    for w in (1,2):
        for i in range(1,k+1):
            a,b=f'T{w}_{i}',f'S{w}_{i}'
            for key in ('charge_start','charge_end','F_start','F_end'):yield f'{key}[{a},{b}]'
            if w==1:
                for j in range(1,k+1):yield f'charge_chain[{a},{b},T2_{j}]'


def decode_point(k,values):
    E=2*k*k+6*k;expected=2*E+12*k+k*k
    compact=isinstance(values,dict) and values.get('encoding')=='default_zero_named_v1'
    if compact:
        if set(values)!=set(('encoding','zero_default','nonzero_values')) or values['zero_default']!=0:raise ValueError("Invalid sparse graph variable contract")
        values=values['nonzero_values']
    elif not isinstance(values,dict) or len(values)!=expected:raise ValueError("Incorrect original variable vector length")
    if not isinstance(values,dict):raise ValueError("Invalid sparse coefficients")
    def link_arrays():
        return {key:np.zeros((2,k) if key in ('start','end','charge') else (k,k)) for key in ('start','end','charge','direct','post')}
    x=link_arrays();f=link_arrays();q=np.zeros((2,2,k));events={t:np.zeros((2,k)) for t in ('charge_start','charge_end','F_start','F_end')};chain=np.zeros((k,k))
    def node(s):
        match=re.fullmatch(r'([TS])([12])_([1-9][0-9]*)',s)
        if not match:raise ValueError('Unknown service node')
        kind,w,num=match.groups();i=int(num)-1
        if i>=k:raise ValueError('Unknown service index')
        return int(kind=='S'),int(w)-1,i
    for name,value in values.items():
        if type(value) not in (int,float,bool) or not math.isfinite(value) or compact and value==0:raise ValueError('Invalid variable value')
        pre,bracket=name.split('[',1)
        if not bracket.endswith(']'):raise ValueError('Invalid variable name')
        ns=bracket[:-1].split(',')
        if pre in ('x','connectivity_flow') and len(ns)==2:
            a,b=ns;family=f if pre=='connectivity_flow' else x
            if a=='__start' or b=='__end':
                kind,w,i=node(b if a=='__start' else a)
                if kind:raise ValueError('Invalid depot arc')
                family['start' if a=='__start' else 'end'][w,i]=value
            else:
                u,w,i=node(a);v,t,j=node(b)
                if u==0 and v==1 and w==t and i==j:family['charge'][w,i]=value
                elif w==0 and t==1 and v==0:family['post' if u else 'direct'][i,j]=value
                else:raise ValueError('Nonexistent service arc')
        elif pre=='q' and len(ns)==1:q[node(ns[0])]=value
        elif pre in events and len(ns)==2:
            u,w,i=node(ns[0])
            if u or ns[1]!='S'+ns[0][1:]:raise ValueError('Invalid charging session')
            events[pre][w,i]=value
        elif pre=='charge_chain' and len(ns)==3:
            u,w,i=node(ns[0]);v,t,j=node(ns[2])
            if u or w or v or t!=1 or ns[1]!='S'+ns[0][1:]:raise ValueError('Invalid charger connection')
            chain[i,j]=value
        else:raise ValueError('Unknown service variable')
    return x,f,q,events,chain,expected


def assess_bus(d,candidate):
    try:
        k,a,b,u,h,Q,rate,br,prices=parameters(d);x,f,q,events,chain,total=decode_point(k,candidate['decision_values'])
        def lower(lhs,rhs,label):
            if np.any(np.asarray(lhs)<np.asarray(rhs)-1e-5):raise ValueError(label)
        def eq(lhs,rhs,label):
            if np.any(np.abs(np.asarray(lhs)-np.asarray(rhs))>1e-5):raise ValueError(label)
        for val in [*x.values(),chain]:
            eq(val,np.rint(val),'binary integrality');lower(val,0,'binary bounds');lower(1,val,'binary bounds')
        for tag in f:lower(f[tag],0,'connectivity flow');lower((4*k)*x[tag],f[tag],'forest flow capacity')
        def service_balance(v):
            tin=v['start'].copy();tin[1]+=v['post'].sum(axis=0)+v['direct'].sum(axis=0)
            tout=v['end']+v['charge'];tout[0]+=v['direct'].sum(axis=1)
            cout=np.zeros((2,k));cout[0]=v['post'].sum(axis=1)
            return tin,tout,v['charge'],cout
        ti,to,ci,co=service_balance(x);fi,fo,hi,ho=service_balance(f)
        eq(ti,to,'trip degree balance');eq(to,1,'all trips served');eq(ci,co,'charger degree balance');lower(1,co,'single visit')
        eq(fi-fo,to,'trip connectivity');eq(hi-ho,co,'charger connectivity');eq(x['start'].sum(),x['end'].sum(),'depot flows');lower(k,x['start'].sum(),'fleet size')
        lower(q,0,'nonnegative battery');lower(Q,q,'battery cap');lower(q[0],u+h,'safe trip reserve')
        i,j=np.nonzero(x['direct']>.5)
        lower(a[1,j],b[0,i]+1,'direct travel time');lower(q[0,0,i]-u[0,i]-1,q[0,1,j],'direct energy')
        start,end=events['charge_start'],events['charge_end'];lower(start,0,'charge time');lower(end,start,'charge interval');lower(br[-1],end,'tariff horizon')
        eq(events['F_start'],integral(start,br,prices),'tariff start');eq(events['F_end'],integral(end,br,prices),'tariff end')
        selected=x['charge']>.5;eq(start[~selected],0,'unused charge start');eq(end[~selected],0,'unused charge end')
        eq(start[selected],(b+1)[selected],'arrival at charger');eq(end[selected],(start+(Q-q[1])/rate)[selected],'full recharge duration');lower((q[0]-u-1)[selected],q[1][selected],'battery entering charger')
        eq(chain,x['charge'][0,:,None]*x['post'],'charger arc conjunction')
        i,j=np.nonzero(chain>.5);lower(a[1,j],end[0,i]+1,'depart charger to next service')
        i,j=np.nonzero(x['post']>.5);lower(Q-1,q[0,1,j],'post-charge deadhead battery')
        mask=x['end']>.5;lower((q[0]-u)[mask],0,'terminal energy')
        if 'objective_value' in candidate and not math.isfinite(candidate['objective_value']):raise ValueError('Nonfinite objective')
        val=float(d['vehicle_cost']*x['start'].sum()+(events['F_end']-events['F_start']).sum());eq(val,candidate.get('objective_value',val),'recomputed objective')
        return dict(passed=True,original_variables_checked=total,buses_dispatched=int(x['start'].sum()),all_trip_and_charge_rows_checked=True,objective_recomputed=val)
    except (KeyError,ValueError,TypeError,IndexError,ArithmeticError) as ex:return dict(passed=False,violation=str(ex))


def check_submission(data,candidate,ctx):
    from field_alignment import align_variable_values
    k=data['fleet_size'];src=next((key for key in ('decision_values','variables','variable_values') if key in candidate),'decision_values');values=candidate.get(src)
    if not isinstance(values,dict) or ctx['name_map'].get('variables'):
        names=list(coordinate_names(k));v=align_variable_values(ctx,names,values,src);values=v if isinstance(v,dict) else dict(zip(names,v,strict=True))
    report=assess_bus(data,dict(candidate,decision_values=values))
    if not report['passed'] and isinstance(values,dict) and values.get('encoding')!='default_zero_named_v1' and not ctx['name_map'].get('variables'):
        if any(tag in report.get('violation','') for tag in ('Unknown','Nonexistent','Invalid variable name','not enough values to unpack')):
            names=list(coordinate_names(k));aligned=align_variable_values(ctx,names,values,src)
            values=aligned if isinstance(aligned,dict) else dict(zip(names,aligned,strict=True))
            report=assess_bus(data,dict(candidate,decision_values=values))
    if report['passed'] and ctx['export_values']:ctx['exported_values']=values
    return report


def solve_waves(data,left,mem):
    from scipy import sparse
    import gurobipy as gp
    from gurobipy import GRB
    k,a,b,u,h,Q,rate,br,prices=parameters(data);e=k*k;idx=np.arange(e,dtype=np.int32)
    if np.ptp(a[0])!=0 or np.ptp(a[1])!=0 or np.max(b[0])>=np.min(a[1]) or np.min(b-a)<=0:raise ValueError('Two nonoverlapping simultaneous service waves are required')
    if np.any(Q<u[0]+h[0]) or np.any(Q-1<u[1]+h[1]) or np.min(u[0])+np.min(u[1])+1<=Q:raise ValueError('Inconsistent original battery limits')
    if data['vehicle_cost']<0:raise ValueError('Negative fleet cost')
    st=b[0]+1;en=st+(u[0]+1)/rate;tariffs=integral(en,br,prices)-integral(st,br,prices)
    allowed=(en[:,None]+1<=a[1][None,:]+1e-9)
    if not np.diag(allowed).all():raise ValueError('Published construction does not admit its service matching')
    # Two simultaneous waves exhaust the fleet. A first-wave trip cannot be
    # joined directly to a second trip. Its unique charging copy is mandatory.
    # Positive tariffs attain their per-bus lower bound at the largest incoming
    # SOC; all selected buses then leave their charge copy full.
    Krow=sparse.csr_matrix((np.ones(e),idx,np.arange(0,e+1,k,dtype=np.int32)),shape=(k,e))
    Kcol=sparse.coo_matrix((np.ones(e),(idx%k,idx)),shape=(k,e)).tocsr();eye=sparse.eye(e,format='csr');ik=sparse.eye(k,format='csr')
    # The native flow at every service node is retained after substituting the
    # unique first trip and charger predecessor. The terminal flows may vary.
    matrix=sparse.bmat([[Krow,None,None],[Kcol,None,None],[None,Kcol,-ik],[None,Krow,None],[-(4*k)*eye,eye,None]],format='csc')
    rhs=np.r_[np.ones(3*k),np.full(k,4*k-2),np.zeros(e)];sense=np.r_[np.full(3*k,b'='),np.full(k+e,b'<')]
    diagonal=np.arange(k)*(k+1);start=np.zeros(2*e+k);start[diagonal]=1;start[e+diagonal]=1
    upper=np.r_[allowed.ravel(),np.full(e,4*k),np.full(k,4*k)]
    lower=data['vehicle_cost']*k+math.fsum(tariffs)
    del Krow,Kcol,ik,eye
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('SoftMemLimit',mem());env.start()
        with gp.loadModel(env=env,numvars=2*e+k,numconstrs=len(rhs),obj=np.r_[np.repeat(tariffs,k),np.zeros(e+k)],ub=upper,
            vtype=np.r_[np.full(e,b'B'),np.full(e+k,b'C')],rhs=rhs,sense=sense,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            model.ObjCon=data['vehicle_cost']*k;x=gp.MVar.fromlist(model.getVars());x.Start=start;model.Params.SolutionLimit=1;model.Params.TimeLimit=max(.01,left()-25)
            def certified(native,where):
                if where==GRB.Callback.MIPSOL and abs(native.cbGet(GRB.Callback.MIPSOL_OBJ)-lower)<1e-5:native.terminate()
            model.optimize(certified)
            if not model.SolCount or abs(model.ObjVal-lower)>1e-5:raise ValueError('A native solution at the charging lower bound was not returned')
            point=x.X;assignment=np.rint(point[:e]).reshape(k,k);flow=point[e:2*e].reshape(k,k);tail=point[2*e:]
            result=dict(status='optimal',objective_value=model.ObjVal,best_bound=lower,mip_gap=0,native_status=model.Status,runtime_seconds=model.Runtime,
                       solver_metadata=dict(actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                             original_registered_variables=5*e+24*k),
                       certificate='Both waves require the entire fleet. Two trips without their intermediate charge exceed battery capacity. Each first bus must buy at least its trip energy plus the deadhead to its charger. Tariffs are nonnegative and the returned matching attains this lower bound.')
    z={}
    def put(name,num):
        if num: z[name]=float(num)
    for i,j in zip(*np.nonzero(assignment)):
        l,r,c=f'T1_{i+1}',f'T2_{j+1}',f'S1_{i+1}'
        stages=[('__start',l), (l,c),(c,r),(r,'__end')]
        for a0,b0 in stages:put(f'x[{a0},{b0}]',1)
        f=flow[i,j]
        for (a0,b0),amount in zip(stages,(f+2,f+1,f,tail[j])):put(f'connectivity_flow[{a0},{b0}]',amount)
        put(f'q[{l}]',Q);put(f'q[{c}]',Q-u[0,i]-1);put(f'q[{r}]',Q-1)
        put(f'charge_chain[{l},{c},{r}]',1)
        for key,val in [('charge_start',st[i]),('charge_end',en[i]),('F_start',integral(st[i],br,prices)),('F_end',integral(en[i],br,prices))]:put(f'{key}[{l},{c}]',val)
    result['decision_values']={'encoding':'default_zero_named_v1','zero_default':0,'nonzero_values':z}
    result['validation']=assess_bus(data,result)
    if not result['validation']['passed']:raise ValueError(str(result['validation']))
    return result
