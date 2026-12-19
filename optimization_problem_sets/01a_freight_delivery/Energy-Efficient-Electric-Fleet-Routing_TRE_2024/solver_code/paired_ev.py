def memory_settings():
    """Reserve 20% of currently available physical and commit memory for other allocations."""
    import os
    if os.name == 'nt':
        import ctypes
        class Status(ctypes.Structure):
            _fields_ = [('length',ctypes.c_uint32),('load',ctypes.c_uint32)] + [(name,ctypes.c_uint64) for name in
                       ('total_physical','available_physical','total_commit','available_commit','total_virtual','available_virtual','reserved')]
        status=Status();status.length=ctypes.sizeof(Status)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            raise ctypes.WinError()
        physical,commit=status.available_physical,status.available_commit
    else:
        import psutil
        physical=psutil.virtual_memory().available
        commit=physical+psutil.swap_memory().free
    usable=min(physical,commit)/1e9
    if usable<1.0:
        raise MemoryError('Less than 1 GB available for this model and the host')
    limit=0.80*usable
    return dict(available_physical_gb=physical/1e9,available_commit_gb=commit/1e9,
                soft_mem_limit_gb=limit,reserve_fraction=0.20)

"""Shared EV fleet on paired delivery regions with one optional charging copy each."""
def ev_data(d):
    import numpy as np
    W=d['vehicles'];clients=d['customers'];F=d['charging_copies'];n=len(W);N=['__start',*clients,*F,'__end'];nodes=d['node'];A=[tuple(v) for v in d['arcs']];idx={k:i for i,k in enumerate(N)};arc={k:i for i,k in enumerate(A)};na=len(A);nn=len(N)
    if len(clients)!=2*n or len(F)!=n or len(idx)!=nn or len(arc)!=na or d['period_breaks']!=[0,15] or d['charge_setup']!=0 or len(set(W))!=n:raise ValueError('Unsupported fleet, period or node sets')
    routes=np.empty((n,2,4),int);capacity=[];demand=np.array([nodes[i]['demand'] for i in N]);service=np.array([nodes[i]['service_time'] for i in N]);power=np.array([nodes[i]['charge_power'] for i in N]);st,ed=N[0],N[-1];edges={(st,ed)};drive=d['period']['0'];time,energy,dist=np.array([[drive[i][j][k] for i,j in A] for k in ('time','energy','distance')]);src,dst=np.array([(idx[i],idx[j]) for i,j in A],np.int32).T
    for i,(f,v) in enumerate(zip(F,W)):
        a,b=clients[2*i:2*i+2];vdata=d['vehicle'][v];cfg=dict(departure=0,return_deadline=11,charge_deadline=15,battery_min=0,battery_initial=8,battery_max=8,battery_terminal=8,charge_power=4)
        if any(vdata[k]!=vv for k,vv in cfg.items()):raise ValueError('Incompatible vehicle energy or time parameters')
        capacity.append(vdata['capacity'])
        if capacity[-1]!=nodes[a]['demand']+nodes[b]['demand']:raise ValueError('Vehicle capacity must equal the calibrated pair demand')
        for j,(x,y) in enumerate([(a,b),(b,a)]):
            sequence=[st,x,f,y,ed];path=list(zip(sequence,sequence[1:]));edges.update(path+[(x,y)]);routes[i,j]=[arc[edge] for edge in path]
            if sum(energy[arc[edge]] for edge in [(st,x),(x,y),(y,ed)])<=8:raise ValueError('Direct tour does not require charging')
    C=np.arange(1,2*n+1);fc=np.arange(2*n+1,3*n+1);idle=arc[st,ed];
    if any(demand[C]<2) or any(demand[C]>4) or np.any(time[np.arange(na)!=idle]!=1) or any(energy[np.arange(na)!=idle]>7) or any(energy[np.arange(na)!=idle]<2) or set(A)!=edges or any(demand[C]<=0) or (demand[np.r_[0,fc,nn-1]]!=0).any() or (service[C]!=1).any() or (service[np.r_[0,fc,nn-1]]!=0).any() or not np.array_equal(power,np.r_[np.zeros(2*n+1),np.full(n+1,4)]) or (energy<0).any() or (dist<0).any() or (time<0).any() or any(v[idle]!=0 for v in (time,energy,dist)):raise ValueError('Input does not match paired charging-region structure')
    upper=sum(max(energy[src==i],default=0) for i in range(nn-1));off=0;ix={}
    for key,shape in [('slack',()),*[(k,(n,nn)) for k in ('T','B','Q','D')],*[(k,(n,nn-1)) for k in ('E','C','period')],*[(k,(n,na)) for k in ('x','b','connectivity','arc_period')],*[(k,(n,n)) for k in ('need_expr','need','positive_need')],*[(k,(n,)) for k in ('total_charge','planned_energy','travel_time')],('total_fuel',())]:
        count=int(np.prod(shape));ix[key]=np.arange(off,off+count,dtype=np.int32).reshape(shape);off+=count
    original_vars=off-(3*n+1);linear=n*(2+3*(nn-2)+2*(nn-1)+2*(nn-1-n)+5*na+4*n+5)+len(C);general=n*(2+4*n+2*(nn-1)+5*na);return dict(d=d,n=n,W=W,N=N,A=A,L=nn,m=na,src=src,dst=dst,routes=routes,fc=fc,cl=C,idle=idle,service=service,demand=demand,power=power,tt=time,ee=energy,dd=dist,cap=np.array(capacity),upper=upper,ix=ix,nv=off,orig=original_vars,rows=linear+general)

def ev_plan(b,assigned=None,orientations=None):
    import numpy as np
    n=b['n'];ix=b['ix'];v=np.zeros(b['nv']);costs=b['ee'][b['routes']].sum(2);choice=costs.argmin(1);assigned=np.arange(n) if assigned is None else np.asarray(assigned,int);choice=choice[assigned] if orientations is None else np.asarray(orientations,int);lower=float(costs[assigned,choice].sum());v[ix['slack']]=1
    for i,which in enumerate(choice):
        route=b['routes'][assigned[i],which];prior=0;charge=0;E=8.;T=Q=D=0.;planned=b['ee'][route].sum();travel=(b['service'][b['src'][route]]+b['tt'][route]).sum();v[ix['B'][i,0]]=8
        for j,a in enumerate(route):
            s=b['src'][a];dest=b['dst'][a];v[ix['x'][i,a]]=v[ix['arc_period'][i,a]]=1;v[ix['period'][i,s]]=1;v[ix['connectivity'][i,a]]=3-j;fuel=b['ee'][a];v[ix['b'][i,a]]=fuel
            if j==2:
                charge=8-E;v[ix['E'][i,s]]=charge;v[ix['C'][i,s]]=1;T+=charge/4;E+=charge
            E-=fuel;D+=b['dd'][a];Q+=b['demand'][s];T+=b['service'][s]+b['tt'][a];v[ix['T'][i,dest]]=T;v[ix['B'][i,dest]]=E;v[ix['Q'][i,dest]]=Q;v[ix['D'][i,dest]]=D
        v[ix['total_charge'][i]]=charge;v[ix['planned_energy'][i]]=planned;v[ix['travel_time'][i]]=travel;qneed=planned-charge+v[ix['E'][i,b['fc']]];v[ix['need_expr'][i]]=qneed;v[ix['need'][i]]=np.maximum(0,qneed);v[ix['positive_need'][i]]=(qneed>=0)
    v[ix['total_fuel']]=lower;return v,lower

def ev_matrix(b):
    import numpy as np
    from scipy import sparse
    ix=b['ix'];n=b['n'];m=b['m'];L=b['L'];cl=b['cl'];fc=b['fc'];s=b['src'];j=b['dst'];sv=b['service'];cons=b['ee'];time=b['tt'];cap=b['cap'];demand=b['demand'];sl,T,B,Q,D,E,C,per,x,fuel,flow,act,expr,need,sign,tot,planned,drive,obj=ix.values();rr=[];cc=[];vv=[];rhs=[];sense=[];off=0
    def row(shape,right,sgn,*pieces):
        nonlocal off
        cnt=int(np.prod(shape));ids=np.arange(off,off+cnt,dtype=np.int32).reshape(shape);off+=cnt;rhs.append(np.broadcast_to(right,shape).ravel());sense.append(np.full(cnt,sgn,dtype='S1'))
        for col,val,*many in pieces:
            a,j,v=np.broadcast_arrays(ids[...,None] if many else ids,col,val);rr.append(a.ravel());cc.append(j.ravel());vv.append(v.astype(float,copy=False).ravel())
    K=(n,);G=(n,m);H=(n,n);V=(n,L-1);row(K,1,'=',(x[:,s==0],1,1));row(K,1,'=',(x[:,j==L-1],1,1));row(K,0,'=',(T[:,0],1));row(K,8,'=',(B[:,0],1));row(K,0,'=',(Q[:,0],1));row(K,0,'=',(D[:,0],1));row(K,52,'<',(B[:,-1],-1),(T[:,-1],4));row(K,0,'=',(tot,1),(E,-1,1));row(K,0,'=',(planned,1),(act,-cons,1));row(K,0,'=',(drive,1),(act,-(sv[s]+time),1));row(K,1,'=',(per[:,0],1))
    for nodes in (cl,fc):
        out=np.stack([np.flatnonzero(s==v) for v in nodes]);inc=np.stack([np.flatnonzero(j==v) for v in nodes]);shape=(n,len(nodes));row(shape,0,'=',(per[:,nodes],1),(x[:,out],-1,1));row(shape,0,'=',(per[:,nodes],1),(x[:,inc],-1,1));row(shape,1,'<',(per[:,nodes],1));row(shape,0,'=',(flow[:,inc],1,1),(flow[:,out],-1,1),(per[:,nodes],-1))
    row((2*n,),1,'=',(per[:,cl].T,1,1));row(V,0,'<',(C,1),(per,-1));row(H,0,'<',(E[:,fc],1),(C[:,fc],-8));row(H,8,'<',(E[:,fc],1),(B[:,fc],1));row(G,0,'<',(flow,1),(x,-L));row(G,0,'<',(fuel,1),(x,-8));row(G,0,'<',(act,1),(x,-1));row(G,0,'<',(act,1),(per[:,s],-1));row(G,-1,'>',(act,1),(x,-1),(per[:,s],-1));row(G,0,'>',(fuel,1),(act,-cons));row(H,40,'<',(E[:,fc],1),(need,-1),(C[:,fc],40));row(H,160,'<',(tot[:,None],1),(drive[:,None],4),(C[:,fc],116));row(H,0,'=',(expr,1),(planned[:,None],-1),(tot[:,None],1),(E[:,fc],-1));row(H,0,'>',(need,1),(expr,-1));mm=(L-2)*8;row(H,mm,'<',(need,1),(expr,-1),(sign,mm));row(H,0,'<',(need,1),(sign,-b['upper']));row((1,),0,'=',(obj,1),(B[:,0],-1,1),(B[:,-1],1,1),(tot,-1,1))
    for trig,limit,target,pieces in [(x,24,0,[(B[:,j],1),(B[:,s],-1),(fuel,1),(E[:,s],-1)]),(x,16,demand[s],[(Q[:,j],1),(Q[:,s],-1)]),(act,20,sv[s]+time,[(T[:,j],1),(T[:,s],-1),(E[:,s],-np.where(b['power'][s]>0,.25,0))])]:
        row(G,np.asarray(target)+limit,'<',*pieces,(trig,limit));row(G,np.asarray(target)-limit,'>',*pieces,(trig,-limit))
    return sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(off,b['nv'])).tocsc(),np.concatenate(rhs),np.concatenate(sense)

def ev_encode(b,v):
    import numpy as np
    arrays={}
    for k,ix in list(b['ix'].items())[:-4]:
        a=v[ix].ravel();start=np.r_[0,np.flatnonzero(a[1:]!=a[:-1])+1];arrays[k]=dict(lengths=np.diff(np.r_[start,len(a)]).tolist(),values=a[start].tolist())
    return dict(encoding='row-major value runs; vehicles and arcs use input order; nodes use start, customers, charging_copies, end; charging needs use the charging-copy order',arrays=arrays)

def ev_decode(b,candidate):
    import numpy as np
    ix=b['ix'];v=np.zeros(b['nv']);raw=candidate.get('decision_values',candidate.get('variables'));W=b['W'];N=b['N'];A=b['A']
    if raw is None:
        for key,ind in list(ix.items())[:-4]:
            rec=candidate['electric_routes']['arrays'][key];ln=np.asarray(rec['lengths']);vv=np.asarray(rec['values'],float)
            if ln.ndim!=1 or ln.shape!=vv.shape or not np.issubdtype(ln.dtype,np.integer) or min(ln,default=0)<1 or max(ln,default=0)>ind.size or int(ln.sum())!=ind.size:raise ValueError('Invalid encoded EV decision '+key)
            v[ind.ravel()]=np.repeat(vv,ln)
    else:
        v[ix['slack']]=raw['open_period_slack']
        for i,w in enumerate(W):
            for k in ('T','B','Q','D','E','C','period'):
                v[ix[k][i]]=[raw[f'{k}[{w}][{j}'+(',0]' if k=='period' else ']')] for j in N[:ix[k].shape[1]]]
            for k in ('x','b','connectivity','arc_period'):
                names=[f'x[{w},{s},{j}]' if k=='x' else f'arc_period[{w},{s},{j},0]' if k=='arc_period' else f'{k}[{w}][{s},{j}]' for s,j in A];v[ix[k][i]]=[raw[n] for n in names]
            for k in ('need','need_expr','positive_need'):v[ix[k][i]]=[raw[f'{k}[{w},{N[z]}]'] for z in b['fc']]
    return v

def ev_check(d,candidate):
    import numpy as np,math
    b=ev_data(d);v=ev_decode(b,candidate);obj=float(candidate.get('objective_value',candidate.get('objective')));ix=b['ix'];sl,T,B,Q,D,E,C,pe,x,fuel,flow,act,expr,need,sign,_,_,_,_=[v[k] for k in ix.values()];s=b['src'];j=b['dst'];fc=b['fc'];clients=b['cl'];n=b['n'];L=b['L'];inc={i:np.flatnonzero(j==i) for i in range(1,L)};out={i:np.flatnonzero(s==i) for i in range(L-1)};visit=np.column_stack([x[:,out[i]].sum(1) for i in range(L-1)]);peak=0.;bad={}
    if not np.isfinite(v).all() or not math.isfinite(obj):raise ValueError('Nonfinite EV solution')
    def chk(k,raw,eq=False):
        nonlocal peak
        d=np.asarray(raw);value=float((np.abs(d) if eq else d).max(initial=0));peak=max(peak,value)
        if value>1e-5:bad[k]=max(bad.get(k,0),value)
    for k in ('slack','T','B','Q','D','E','C','period','x','b','connectivity','arc_period','need','positive_need'):chk('nonneg_'+k,-v[ix[k]])
    for k in ('C','period','x','arc_period','positive_need'):
        a=v[ix[k]];chk('binary_ub',a-1);chk('integer',np.abs(a-np.rint(a)))
    chk('time_domain',T-11);chk('load_domain',Q-b['cap'][:,None]);chk('battery_domain',B-8);chk('fuel_domain',fuel-8);chk('slack',sl-1);chk('start_degree',visit[:,0]-1,True);chk('end_degree',x[:,inc[L-1]].sum(1)-1,True);chk('idle_charge',E[:,0][x[:,b['idle']]>.5],True);chk('idle_indicator',C[:,0][x[:,b['idle']]>.5],True)
    for i in range(1,L-1):chk('visit_balance',visit[:,i]-x[:,inc[i]].sum(1),True);chk('visit_upper',visit[:,i]-1);chk('connectivity_conservation',flow[:,inc[i]].sum(1)-flow[:,out[i]].sum(1)-visit[:,i],True)
    chk('visit_customers',visit[:,clients].sum(0)-1,True);chk('period_selection',pe-visit,True);chk('period_start',-T[:,:-1][pe>.5]);chk('last_period_closed',T[:,:-1][pe>.5]-15);chk('charge_visit',C-visit);unused=b['power'][:-1]==0;chk('no_station',C[:,unused],True);chk('no_energy',E[:,unused],True);cf=C[:,fc]>.5;chg=E[:,fc];chk('inactive_charge',chg[~cf],True);chk('charge_capacity',(chg+B[:,fc]-8)[cf]);chk('connectivity_cap',flow-L*x);chk('arc_fuel_cap',fuel-8*x);sel=x>.5;use=act>.5;chk('battery_arc',(B[:,j]-B[:,s]+fuel-E[:,s])[sel],True);chk('load_arc',(Q[:,j]-Q[:,s]-b['demand'][s])[sel],True);chk('active_x',act-x);chk('active_period',act-pe[:,s]);chk('active_and',x+pe[:,s]-1-act);time=b['service'][s]+b['tt'];duration=E[:,s]*np.where(b['power'][s]>0,.25,0);chk('travel_time',(T[:,j]-T[:,s]-time-duration)[use],True);chk('distance',(D[:,j]-D[:,s]-b['dd'])[use],True);chk('fuel_lower',(b['ee']-fuel)[use]);av=act@time;lv=act@b['ee'];total=E.sum(1);other=total[:,None]-chg;chk('charging_time_span',(chg-4*(11-av[:,None]-other/4))[cf]);chk('charging_need_expr',expr-lv[:,None]+other,True);chk('need_above',expr-need);chk('need_below',need-expr-(L-2)*8*(1-sign));chk('need_sign',need-b['upper']*sign);chk('charge_needed',(chg-need)[cf]);chk('origin_time',T[:,0],True);chk('origin_battery',B[:,0]-8,True);chk('origin_load',Q[:,0],True);chk('origin_distance',D[:,0],True);chk('end_recharge',8-B[:,-1]-4*(15-T[:,-1]));cost=float((B[:,0]-B[:,-1]+total).sum());chk('objective',cost-obj,True);return dict(passed=not bad,variables=b['orig'],constraints=b['rows'],method='original_active_EV_arcs_energy_load_connectivity_charging_need_span_and_closed_last_period',violations=bad,max_violation=peak,objective_recomputed=cost)

def solve_ev_assignments(data,limit=3600):
    """Optimize the actual shared fleet assignment, then restore every original EV quantity."""
    import os,time
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    start=time.monotonic();deadline=min(start+float(limit),float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    b=ev_data(data);n=b['n'];capacity=b['cap'];cost=b['ee'][b['routes']].sum(2)
    pre=b['ee'][b['routes'][:,:,:2]].sum(2);post=b['ee'][b['routes'][:,:,2:]].sum(2)
    if np.max(pre)>8 or np.max(post)>8 or np.max(6+pre/4)>11 or np.max(6+(pre+post)/4)>15:raise ValueError('A charged route cannot cover this road graph')
    vehicles,regions=np.nonzero(capacity[:,None]==capacity);vehicles=np.repeat(vehicles,2);regions=np.repeat(regions,2)
    which=np.tile([0,1],len(vehicles)//2);N=len(which);ids=np.arange(N,dtype=np.int32)
    # Every vehicle serves one region: there are two positive-demand customers
    # per region, no inter-region roads and the same number of vehicles as
    # regions. Their total payloads equal total fleet payload. Equality thus
    # holds in every assigned vehicle's capacity relation.
    matrix=sparse.coo_matrix((np.ones(2*N),(np.r_[vehicles,n+regions],np.r_[ids,ids])),shape=(2*n,N)).tocsc()
    warm=((vehicles==regions)&(which==np.argmin(cost,axis=1)[regions])).astype(float)
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=N,numconstrs=2*n,obj=cost[regions,which],lb=np.zeros(N),ub=np.ones(N),
                vtype=np.full(N,b'B'),sense=np.full(2*n,b'='),rhs=np.ones(2*n),
                constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            model.setAttr('Start',warm);model.Params.TimeLimit=max(.001,deadline-time.monotonic());model.optimize()
            if not model.SolCount:raise ValueError('No native fleet assignment incumbent')
            picked=np.flatnonzero(np.asarray(model.getAttr('X'))>.5);sort=np.argsort(vehicles[picked]);picked=picked[sort]
            if not np.array_equal(vehicles[picked],np.arange(n)) or len(set(regions[picked]))!=n:raise ValueError('Incomplete fleet matching')
            native=dict(variables=model.NumVars,constraints=model.NumConstrs)
            meta=dict(raw_status=model.Status,actual_counts=native,runtime_seconds=model.Runtime,remaining_gurobi_limit=model.Params.TimeLimit,
                      peak_allocated_GB=model.MaxMemUsed,native_objective=model.ObjVal,native_best_bound=model.ObjBound,
                      full_source_variables=b['orig'],full_source_constraints=b['rows'],total_solve_limit_seconds=limit)
    v,charged=ev_plan(b,regions[picked],which[picked]);lower=float(cost.min(1).sum());enc=ev_encode(b,v)
    del v,b
    if abs(charged-meta['native_objective'])>1e-6 or abs(charged-lower)>1e-6:raise ValueError('Restored battery schedule does not attain the regional energy bound')
    sol=dict(status='optimal',objective_value=charged,best_bound=lower,mip_gap=0.,solver_metadata=meta,electric_routes=enc,
             optimality_certificate=dict(lower_bound=lower,method='A single shared vehicle-to-region matching on all usable physical road tours. The explicit native match attains the sum of minimum region energy over both possible charging orientations.'))
    sol['validation']=ev_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol


def solve_ev(data,limit=3600):
    if len(data["vehicles"])>=250:return solve_ev_assignments(data,limit)
    import numpy as np,gurobipy as gp,time,os
    start=time.monotonic();deadline=min(start+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=ev_data(data);ix=b['ix'];nv=b['nv'];warm,lower=ev_plan(b);mat,rhs,sense=ev_matrix(b);ub=np.full(nv,gp.GRB.INFINITY);lb=np.zeros(nv);vt=np.full(nv,b'C');ub[ix['slack']]=1;ub[ix['B']]=ub[ix['b']]=ub[ix['E']]=8;ub[ix['T']]=11;ub[ix['Q']]=b['cap'][:,None];lb[ix['need_expr']]=-gp.GRB.INFINITY;ub[ix['E'][:,b['power'][:-1]==0]]=0
    for k in ('C','period','x','arc_period','positive_need'):ub[ix[k]]=1;vt[ix[k]]=b'B'
    ub[ix['C'][:,b['power'][:-1]==0]]=0;lb[ix['total_fuel']]=lower;cost=np.zeros(nv);cost[ix['total_fuel']]=1;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=cost,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,ub,lb,vt
            # Inactive D values have no original upper bound. Keep these exact distance indicators native.
            from scipy import sparse
            allvars=m.getVars();distance=gp.MVar.fromlist([allvars[i] for i in ix['D'].ravel()]);active=gp.MVar.fromlist([allvars[i] for i in ix['arc_period'].ravel()]);del allvars
            a=ix['D'][:,b['dst']].ravel()-ix['D'].min();c=ix['D'][:,b['src']].ravel()-ix['D'].min();k=np.arange(len(a),dtype=np.int32);inc=sparse.coo_matrix((np.r_[np.ones(len(a)),-np.ones(len(c))],(np.r_[k,k],np.r_[a,c])),shape=(len(a),ix['D'].size)).tocsr();m.addGenConstrIndicator(active,True,inc@distance,'=',np.tile(b['dd'],b['n']));del active,distance,inc;m.Params.Presolve=0;m.Params.MIPGap=1e-7;m.setAttr('Start',warm);m.Params.TimeLimit=max(0,deadline-time.monotonic()-12);m.optimize()
            if not m.SolCount:raise ValueError(f'No native EV incumbent. Raw status {m.Status}')
            v=np.asarray(m.getAttr('X'));val=float(m.ObjVal);bound=float(m.ObjBound);md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs+m.NumGenConstrs),linear_rows=m.NumConstrs,general_rows=m.NumGenConstrs,nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),remaining_gurobi_limit=m.Params.TimeLimit)
    sol=dict(status='optimal' if abs(val-lower)<1e-5 else 'feasible_not_proven_optimal',objective_value=val,best_bound=bound,mip_gap=abs(val-bound)/max(1,abs(val)),solver_metadata=md,electric_routes=ev_encode(b,v),optimality_certificate=dict(lower_bound=lower,method='Connectivity permits each vehicle to serve only one region. Exact coverage forces all vehicles to take both customers in a region. The two direct chains exhaust the battery; the cheaper of its two copy-visiting orientations lower-bounds the route energy. A calibrated capacity assignment and a feasible closed-last-period charging schedule attain the summed bound.'));sol['validation']=ev_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
