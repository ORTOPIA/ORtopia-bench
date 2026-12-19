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

def solar_physical(raw,env):
 import gurobipy as gp
 from gurobipy import GRB

 d=raw['model_data'];S=range(len(d['trips']));N=range(d['stations']);T=range(d['H']);W=range(3);K=range(len(d['charger_types']));dt=1/60;Q=d['Q'];lo=d['lower']*Q;hi=d['upper']*Q
 m=gp.Model('P173_shared_bus_solar_grid',env=env)
 trips=d['trips'];arcs=[(i,j) for i in S for j in S if i!=j and trips[i]['end']+d['dh_time'][i][j]<=trips[j]['start']]
 x=m.addVars(arcs,vtype=GRB.BINARY,name='x');start=m.addVars(S,vtype=GRB.BINARY,name='start');end=m.addVars(S,vtype=GRB.BINARY,name='end');q=m.addVars(S,lb=lo,ub=hi,name='q_after');qd=m.addVars(S,lb=lo,ub=hi,name='q_depot')
 for i in S:
  m.addConstr(start[i]+gp.quicksum(x[j,i] for j in S if (j,i) in x)==1)
  m.addConstr(end[i]+gp.quicksum(x[i,j] for j in S if (i,j) in x)==1)
  m.addGenConstrIndicator(start[i],True,q[i]<=hi-d['start_energy'][i]-trips[i]['energy'])
  m.addGenConstrIndicator(end[i],True,qd[i]<=q[i]-d['end_energy'][i])
 site=m.addVars(N,vtype=GRB.BINARY,name='terminal_site');nc=m.addVars(N,K,vtype=GRB.INTEGER,ub=len(trips),name='terminal_count')
 for n in N:
  m.addConstr(gp.quicksum(nc[n,k] for k in K)<=len(trips)*site[n])
  m.addConstr(gp.quicksum(nc[n,k]*d['charger_types'][k]['power'] for k in K)<=d['station_cap'][n])
 demand={(n,t):[] for n in range(d['stations']+1) for t in T};term={};termenergy={};slots={};plug={}
 for i,j in arcs:
  n=d['trip_station'][i];times=range(trips[i]['end']+d['dh_time'][i][j],trips[j]['start'])
  for t in times:
   plug[i,j,t]=m.addVar(vtype=GRB.BINARY,name=f'plug[{i},{j},{t}]');term[i,j,t]=m.addVar(ub=d['pmax'],name=f'pTer[{i},{j},{t}]')
   m.addConstr(plug[i,j,t]<=x[i,j]);m.addConstr(plug[i,j,t]<=site[n]);m.addConstr(term[i,j,t]<=d['pmax']*plug[i,j,t]);demand[n,t].append(term[i,j,t]);slots.setdefault((n,t),[]).append(plug[i,j,t])
  termenergy[i,j]=dt*gp.quicksum(term[i,j,t] for t in times)
  m.addGenConstrIndicator(x[i,j],True,q[j]<=q[i]+termenergy[i,j]-d['dh_energy'][i][j]-trips[j]['energy'])
  m.addGenConstrIndicator(x[i,j],True,q[i]+termenergy[i,j]<=hi)
 for n,t in slots:
  m.addConstr(gp.quicksum(slots[n,t])<=gp.quicksum(nc[n,k] for k in K));m.addConstr(gp.quicksum(demand[n,t])<=gp.quicksum(nc[n,k]*d['charger_types'][k]['power'] for k in K))
 # Each end trip represents one bus. Dynamic charger assignment uses explicitly indexed physical slots.
 depot_count=m.addVars(K,vtype=GRB.INTEGER,ub=len(trips),name='depot_count');dep={};depplug={};depot=d['stations']
 for i in S:
  times=range(trips[i]['end']+d['end_time'][i],d['H'])
  for t in times:
   for k in K:
    depplug[i,k,t]=m.addVar(vtype=GRB.BINARY,name=f'depplug[{i},{k},{t}]');dep[i,k,t]=m.addVar(ub=min(d['pmax'],d['charger_types'][k]['power']),name=f'pDep[{i},{k},{t}]')
    m.addConstr(depplug[i,k,t]<=end[i]);m.addConstr(dep[i,k,t]<=min(d['pmax'],d['charger_types'][k]['power'])*depplug[i,k,t]);demand[depot,t].append(dep[i,k,t])
   m.addConstr(gp.quicksum(depplug[i,k,t] for k in K)<=end[i])
  energy=dt*gp.quicksum(dep[i,k,t] for k in K for t in times)
  m.addGenConstrIndicator(end[i],True,qd[i]+energy>=hi)
 for k in K:
  for t in T:m.addConstr(gp.quicksum(v for (i,kk,tt),v in depplug.items() if kk==k and tt==t)<=depot_count[k])
 m.addConstr(gp.quicksum(depot_count[k]*d['charger_types'][k]['power'] for k in K)<=d['depot_cap'])
 cost=d['bus_cost']*gp.quicksum(start.values())+gp.quicksum(d['charger_types'][k]['cost']*(depot_count[k]+gp.quicksum(nc[n,k] for n in N)) for k in K)
 m.update()
 return m,demand,cost

def solar_sites(d):
    import numpy as np
    profiles=np.asarray(d['pv_profile'],dtype=float)
    if profiles.ndim!=2 or profiles.shape[1]!=d['H'] or not np.isfinite(profiles).all() or np.any(profiles<0):raise ValueError('Invalid weather profiles')
    return d['stations']+1,len(profiles),d['H'],profiles

def solar_bound(d):
    import numpy as np
    B,W,H,profile=solar_sites(d);price=np.asarray(d['price']);load=np.asarray(d['base_load'])
    # With zero renewable investment choose grid=demand, Qcap=0 and V=1-r*(load+demand)-x*.33*load.
    power=np.asarray(d['station_cap']+[d['depot_cap']])[:,None];r=np.asarray(d['r'])[:,None];x=np.asarray(d['x'])[:,None];g=np.asarray(d['grid_cap'])[:,None]
    # A site's actual demand cannot exceed its installed charger power. A timetable with no station dwell has no terminal demand.
    trips=d['trips'];can_charge=any(i!=j and a['end']+d['dh_time'][i][j]<b['start'] for i,a in enumerate(trips) for j,b in enumerate(trips))
    if not can_charge:power[:-1]=0
    solar=float((profile.mean(0)*price).sum()/60);storage=float(.5*price.sum()/60)
    holds=(np.all(price>=0) and np.all(power+load<=g+1e-8) and np.all(.33*load<=g+1e-8) and np.all(r>=0) and np.all(x>=0) and np.all(1-r*(load+power)-x*.33*load>=.9-1e-9) and solar<=d['PVF']*d['pv_cost'] and storage<=d['PVF']*d['bes_cost'])
    return dict(holds=bool(holds),PV_max_grid_savings_per_kW=solar,PV_cost_per_kW=d['PVF']*d['pv_cost'],BES_max_grid_savings_per_kWh=storage,BES_cost_per_kWh=d['PVF']*d['bes_cost'])

def solar_layout(B,W,H):
    import numpy as np
    ix={};off=0
    for k,shape in [('PVcapacity',(B,)),('BEScapacity',(B,)),('RESsite',(B,)),('Qcap',(B,H)),('demand',(B,H)),('physical_cost',(1,))]+[(k,(B,W,H)) for k in ('grid','pv','PVdirect','BEScharge','BESdischarge','BESenergy','BESmode','voltage','Pflow','Qflow')]+[('cost',(1,))]:
        n=int(np.prod(shape));ix[k]=np.arange(off,off+n,dtype=np.int32).reshape(shape);off+=n
    return ix,off

def solar_matrix(d,lb_cert=None,disable_assets=False):
    import numpy as np
    from scipy import sparse
    B,W,H,P=solar_sites(d);ix,n=solar_layout(B,W,H);a,b,res,qcap,dem,phy,grid,pv,pd,ch,dis,soc,mode,V,flow,qflow,cost=ix.values();rhs=[];senses=[];rowids=[];cols=[];vals=[];off=0
    def row(shape,right,sense,*terms):
        nonlocal off
        count=int(np.prod(shape));ii=np.arange(off,off+count,dtype=np.int32).reshape(shape);off+=count;rhs.append(np.broadcast_to(right,shape).ravel());senses.append(np.full(count,sense,'S1'))
        for index,coef,*many in terms:
            rr,cc,vv=np.broadcast_arrays(ii[...,None] if many else ii,index,coef);rowids.append(rr.ravel());cols.append(cc.ravel());vals.append(vv.astype(float,copy=False).ravel())
    ss=(B,W,H);one=(B,);wide=(slice(None),None,None);pa=a[wide];eb=b[wide];D=dem[:,None,:];U=np.asarray(d['base_load'])[:,None,:];r=np.asarray(d['r'])[wide];x=np.asarray(d['x'])[wide]
    row(one,0,'<',(a,1),(res,-d['pv_cap']));row(one,0,'<',(b,1),(res,-d['bes_cap']));row(ss,0,'<',(pv,1),(pa,-P[None]));row(ss,0,'=',(pv,1),(pd,-1),(ch,-1));row(ss,0,'>',(pd,1),(dis,1),(grid,1),(D,-1));row((B,W),0,'=',(soc[:,:,0],1),(b[:,None],-.5),(ch[:,:,0],-d['eta_c']/60),(dis[:,:,0],1/(60*d['eta_d'])));row((B,W,H-1),0,'=',(soc[:,:,1:],1),(soc[:,:,:-1],-1),(ch[:,:,1:],-d['eta_c']/60),(dis[:,:,1:],1/(60*d['eta_d'])));row(ss,0,'>',(soc,1),(eb,-.1));row(ss,0,'<',(soc,1),(eb,-.9));row(ss,0,'<',(ch,1),(eb,-.5));row(ss,0,'<',(dis,1),(eb,-.5));row(ss,0,'<',(ch,1),(mode,-.5*d['bes_cap']));row(ss,.5*d['bes_cap'],'<',(dis,1),(mode,.5*d['bes_cap']));row(ss,-U,'=',(flow,1),(pd,-1),(dis,-1),(D,1));row(ss,-.33*U,'=',(qflow,1),(qcap[:,None,:],-1));row(ss,1,'=',(V,1),(flow,-r),(qflow,-x));row((B,W),0,'>',(soc[:,:,-1],1),(b[:,None],-.5));price=np.broadcast_to(np.array(d['price'])/(60*W),ss)
    row((1,),0,'=',(cost,1),(phy,-d['PVF']),(a,-d['PVF']*d['pv_cost'],1),(b,-d['PVF']*d['bes_cost'],1),(grid.ravel(),-price.ravel(),1))
    lb=np.zeros(n);ub=np.full(n,np.inf);vt=np.full(n,b'C');obj=np.zeros(n);obj[cost]=1;ub[a]=0 if disable_assets else d['pv_cap'];ub[b]=0 if disable_assets else d['bes_cap'];ub[res]=ub[mode]=1;vt[res]=vt[mode]=b'B';ub[qcap]=np.asarray(d['qcap'])[:,None];ub[grid]=np.asarray(d['grid_cap'])[wide];ub[V]=1.05;lb[V]=.9;ub[flow]=ub[qflow]=np.asarray(d['grid_cap'])[wide];lb[flow]=lb[qflow]=-np.asarray(d['grid_cap'])[wide]
    if lb_cert is not None:lb[cost]=max(0,float(lb_cert)-1e-8)
    mat=sparse.coo_matrix((np.concatenate(vals),(np.concatenate(rowids),np.concatenate(cols))),shape=(off,n)).tocsr()
    return ix,mat,np.concatenate(rhs),np.concatenate(senses),lb,ub,vt,obj

def solar_phys_audit(d,v,tol):
    import math,numpy as np
    trips=d['trips'];S=range(len(trips));N=range(d['stations']);T=range(d['H']);K=range(len(d['charger_types']));lo=d['lower']*d['Q'];hi=d['upper']*d['Q'];peak=0;bad={};nv=rows=0;keys={}
    def chk(label,res):
        nonlocal peak
        peak=max(peak,res)
        if res>tol:bad[label]=max(bad.get(label,0),res)
    def var(k,*i,lb=0,ub=math.inf,integer=False):
        nonlocal nv
        key=k+'['+','.join(map(str,i))+']'
        if key not in keys:
            n=float(v[key])
            if not math.isfinite(n):raise ValueError(key+' nonfinite')
            chk(k+'_bounds',max(lb-n,n-ub));nv+=1;keys[key]=n
            if integer:chk(k+'_integrality',abs(n-round(n)))
        return keys[key]
    def test(k,violation):
        nonlocal rows
        rows+=1;chk(k,violation)
    arcs=[(i,j) for i in S for j in S if i!=j and trips[i]['end']+d['dh_time'][i][j]<=trips[j]['start']];links={e:var('x',*e,ub=1,integer=True) for e in arcs};starts=[var('start',i,ub=1,integer=True) for i in S];ends=[var('end',i,ub=1,integer=True) for i in S];q=[var('q_after',i,lb=lo,ub=hi) for i in S];qd=[var('q_depot',i,lb=lo,ub=hi) for i in S];demand=np.zeros((d['stations']+1,d['H']));slots={};pw=np.array([c['power'] for c in d['charger_types']]);prices=np.array([c['cost'] for c in d['charger_types']]);sites=[var('terminal_site',n,ub=1,integer=True) for n in N];count=np.array([[var('terminal_count',n,k,ub=len(S),integer=True) for k in K] for n in N]);depcount=np.array([var('depot_count',k,ub=len(S),integer=True) for k in K]);use=np.zeros((len(K),len(T)))
    for i in S:
        test('trip_predecessor',abs(starts[i]+sum(z for (j,l),z in links.items() if l==i)-1));test('trip_successor',abs(ends[i]+sum(z for (l,j),z in links.items() if l==i)-1));test('initial_energy',q[i]-hi+d['start_energy'][i]+trips[i]['energy'] if round(starts[i]) else 0);test('return_energy',qd[i]-q[i]+d['end_energy'][i] if round(ends[i]) else 0)
    for n in N:test('station_install',count[n].sum()-len(S)*sites[n]);test('station_power',pw@count[n]-d['station_cap'][n])
    for (i,j),z in links.items():
        n=d['trip_station'][i];energy=0
        for t in range(trips[i]['end']+d['dh_time'][i][j],trips[j]['start']):
            plug=var('plug',i,j,t,ub=1,integer=True);p=var('pTer',i,j,t,ub=d['pmax']);test('trip_plug',plug-z);test('site_plug',plug-sites[n]);test('terminal_charge',p-d['pmax']*plug);slots[n,t]=slots.get((n,t),0)+plug;demand[n,t]+=p;energy+=p/60
        test('linked_energy',q[j]-q[i]-energy+d['dh_energy'][i][j]+trips[j]['energy'] if round(z) else 0);test('linked_capacity',q[i]+energy-hi if round(z) else 0)
    for (n,t),vslot in slots.items():test('station_count',vslot-count[n].sum());test('terminal_capacity',demand[n,t]-pw@count[n])
    for i in S:
        e=0
        for t in range(trips[i]['end']+d['end_time'][i],len(T)):
            total=0
            for k in K:
                cap=min(d['pmax'],pw[k]);plug=var('depplug',i,k,t,ub=1,integer=True);p=var('pDep',i,k,t,ub=cap);test('depot_end',plug-ends[i]);test('depot_power',p-cap*plug);demand[-1,t]+=p;use[k,t]+=plug;total+=plug;e+=p/60
            test('single_charger',total-ends[i])
        test('recharged',hi-qd[i]-e if round(ends[i]) else 0)
    for k in K:
        for t in T:test('depot_count',use[k,t]-depcount[k])
    test('depot_capacity',pw@depcount-d['depot_cap']);cost=d['bus_cost']*sum(starts)+prices@(count.sum(0)+depcount)
    return demand,float(cost),peak,bad,nv,rows

def solar_check(raw,sol,tol=1e-5):
    import numpy as np,math
    d=raw['model_data'];B,W,H,profile=solar_sites(d);dv=sol.get('decision_values',sol.get('variables'));infrastructure=sol.get('bus_solar_dispatch',{});shared=dv if dv is not None else infrastructure['shared'];D,phys,peak,bad,nv,rows=solar_phys_audit(d,shared,tol)
    def check(k,vi):
        nonlocal peak
        z=float(np.max(np.asarray(vi),initial=0));peak=max(peak,z)
        if z>tol:bad[k]=z
    def shared_array(name,shape):
        v=np.array([shared[name+'['+','.join(map(str,i))+']'] for i in np.ndindex(shape)],float).reshape(shape)
        if not np.isfinite(v).all():raise ValueError(name+' nonfinite')
        return v
    shape=(B,W,H);a,b,res=[shared_array(k,(B,)) for k in ('PVcapacity','BEScapacity','RESsite')];qcap=shared_array('Qcap',(B,H));keys=['grid','pv','PVdirect','BEScharge','BESdischarge','BESenergy','BESmode','voltage','Pflow','Qflow']
    def dispatch(k):
        if dv is not None:return shared_array(k,shape)
        if 'common_weather' in infrastructure:
            v=np.asarray(infrastructure['common_weather'][k],float)
            if v.shape!=(B,H):raise ValueError(k+' common-dispatch shape')
            return np.broadcast_to(v[:,None,:],shape)
        v=np.asarray(infrastructure['weather'][k],float)
        if v.shape!=shape:raise ValueError(k+' weather-dispatch shape')
        return v
    G,pv,pd,ch,dis,soc,mode,V,F,Q=[dispatch(k) for k in keys];upper=np.asarray(d['grid_cap'])[:,None,None];load=np.asarray(d['base_load'])[:,None,:];dd=D[:,None,:]
    for k,v in zip(keys,(G,pv,pd,ch,dis,soc,mode,V,F,Q)):
        if not np.isfinite(v).all():raise ValueError(k+' nonfinite')
        if k not in ('Pflow','Qflow'):check(k+'_nonnegative',-v)
    for k,v,limit in [('PV_capacity',a,d['pv_cap']),('BES_capacity',b,d['bes_cap']),('RESsite',res,1),('compensation',qcap,np.array(d['qcap'])[:,None])]:check(k+'_bounds',np.maximum(-v,v-limit))
    check('site_integer',abs(res-np.rint(res)));check('mode_integer',abs(mode-np.rint(mode)));check('mode_upper',mode-1);check('grid_cap',G-upper);check('PV_site',a-d['pv_cap']*res);check('BES_site',b-d['bes_cap']*res);check('voltage_bounds',np.maximum(.9-V,V-1.05));check('P_rating',abs(F)-upper);check('Q_rating',abs(Q)-upper);cap=b[:,None,None];check('PV_irradiance',pv-a[:,None,None]*profile);check('PV_split',abs(pv-pd-ch));check('bus_load',dd-pd-dis-G);prior=np.concatenate([np.broadcast_to(.5*cap,(B,W,1)),soc[:,:,:-1]],axis=2);check('state_of_charge',abs(soc-prior-ch*(d['eta_c']/60)+dis/(60*d['eta_d'])));check('storage_band',np.maximum(.1*cap-soc,soc-.9*cap));check('storage_power',np.maximum(ch-.5*cap,dis-.5*cap));check('storage_mode',np.maximum(ch-.5*d['bes_cap']*mode,dis-.5*d['bes_cap']*(1-mode)));check('terminal_SOC',.5*b[:,None]-soc[:,:,-1]);check('active_flow',abs(F+load-pd-dis+dd));check('reactive_flow',abs(Q+.33*load-qcap[:,None,:]));check('voltage_drop',abs(1-V+np.array(d['r'])[:,None,None]*F+np.array(d['x'])[:,None,None]*Q))
    val=float(d['PVF']*(phys+a.sum()*d['pv_cost']+b.sum()*d['bes_cost'])+np.sum(G.mean(1)*np.array(d['price']))/60);reported=float(sol.get('objective_value',sol.get('objective')))
    if not math.isfinite(reported):raise ValueError('Nonfinite objective')
    check('objective',abs(val-reported));return dict(passed=not bad,variables=nv+B*(3+H+10*W*H),constraints=rows+2*B+B*W*(13*H+1),max_violation=peak,violations=bad,objective_recomputed=val,method='original trip coverage, energy and plug slots, investment, weather storage, radial flows, voltage and cost recomputation')

def solar_solve(raw,limit=3600):
    import gurobipy as gp,numpy as np,os,time
    d=raw['model_data'];start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));mem=memory_settings();cert=solar_bound(d);keys=['grid','pv','PVdirect','BEScharge','BESdischarge','BESenergy','BESmode','voltage','Pflow','Qflow'];basekeys=['PVcapacity','BEScapacity','RESsite','Qcap'];B,W,H,_=solar_sites(d)
    def native(data,master=False,warm=None,lower=None):
        model_data=data['model_data'];b,w,h,_=solar_sites(model_data);ix,A,rhs,senses,lb,ub,vt,obj=solar_matrix(model_data,lower,disable_assets=master);n=len(obj)
        with gp.Env(empty=True) as env:
            env.setParam('LogToConsole',0);env.setParam('Threads',2 if master else 1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
            if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
            env.start();m,demand,icap=solar_physical(data,env)
            try:
                physical=m.getVars();names=[v.VarName for v in physical];block=m.addMVar(n,lb=lb,ub=ub,vtype=vt,obj=obj,name='');m.addMConstr(A,block,senses.astype('U1'),rhs);del A,lb,ub,vt,obj,rhs,senses
                for bb in range(b):
                    for tt in range(h):m.addConstr(block[ix['demand'][bb,tt]].item()==gp.quicksum(demand[bb,tt]))
                m.addConstr(block[ix['physical_cost'][0]].item()==icap);m.Params.MIPGap=1e-8
                if warm is not None:
                    p,dispatch=warm;v=np.zeros(n)
                    for k,i in ix.items():v[i]=dispatch[k]
                    m.setAttr('Start',physical,[p[k] for k in names]);block.Start=v;m.Params.Presolve=0;del v
                m.Params.TimeLimit=max(0,deadline-time.monotonic()-10);m.optimize()
                if not m.SolCount:raise ValueError(f'No native integrated bus/solar policy; status {m.Status}')
                values=block.X;pol=dict(zip(names,m.getAttr('X',physical)));out={k:values[i] for k,i in ix.items()};md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs+m.NumGenConstrs),model_linear=m.NumConstrs,model_general=m.NumGenConstrs,nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,remaining_gurobi_limit=m.Params.TimeLimit,total_solve_limit_seconds=min(3600,limit),returned_native_incumbent=True);return pol,out,float(m.ObjVal),float(m.ObjBound),md
            finally:m.dispose()
    warm=lower=None
    if cert['holds']:
        compact=dict(model_data=dict(d,pv_profile=[d['pv_profile'][0]]));p,v,obj,lower,master=native(compact,master=True);warm=(p,v);cert.update(master=master,lower_bound=lower,method='For any timetable, removing PV and BES permits grid=demand and Qcap=0. Direct PV saves at most the expected profile-price integral per kW installed and battery discharge saves at most its half-C rate-price integral per kWh. Both investment costs cover those upper bounds, so the no-investment fleet-and-charging optimum bounds every full weather policy.')
    p,a,val,bound,md=native(raw,warm=warm,lower=lower)
    for k in basekeys:
        for i in np.ndindex(a[k].shape):p[k+'['+','.join(map(str,i))+']']=float(a[k][i])
    policy=dict(shared=p)
    if all(np.all(a[k]==a[k][:,:1,:]) for k in keys):policy['common_weather']={k:a[k][:,0,:].tolist() for k in keys}
    else:policy['weather']={k:a[k].tolist() for k in keys}
    sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective=val,objective_value=val,best_bound=bound,mip_gap=abs(val-bound)/max(1,abs(val)),bus_solar_dispatch=policy,solver_metadata=md,optimality_certificate=cert);sol['validation']=solar_check(raw,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
