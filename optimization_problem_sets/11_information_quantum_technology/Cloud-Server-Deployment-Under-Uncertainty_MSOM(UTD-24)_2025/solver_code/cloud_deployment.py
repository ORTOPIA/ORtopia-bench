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

"""Sparse deterministic equivalent for a two-datacenter, two-supplier CVaR model."""
def cloud_samples(data, seed, count):
    if count<1 or len(data['sets']['L'])!=2:raise ValueError('Sampling uses two mutually compatible datacenters and a positive scenario count')
    keys=[('up','flat','down')[i%3]+str(i) for i in range(count)]
    data['sets']['Omega']=keys;data.pop('scenarios');data['scenario_samples']=dict(seed=int(seed),count=count,encoding='cloud_integer_tariffs_v1',scenario_order='up, flat, down, repeated; down has one order, otherwise two');return data

def cloud_data(data):
    import numpy as np, random
    sets=data['sets'];d=sets['D1'];loc=sets['L'];sup=sets['S'];t=sets['T'];m=data['mappings'];p=data['parameters'];om=sets['Omega'];N=len(om)
    if len(d)!=2 or len(loc)!=2 or len(sup)!=2 or len(t)!=2 or sets['T1']!=t[:1] or sets['T2']!=t[1:] or len(sets['P'])!=1 or set(m['locations_in_p'][sets['P'][0]])!=set(loc) or set((x['p'],x['t']) for x in data['throughput_constraints'])!={(sets['P'][0],tt) for tt in t} or not all(set(m['L_of_d'][i])==set(loc) and set(m['S_of_d'][i])==set(sup) for i in d) or not N or len(set(om))!=N:raise ValueError('Incompatible axes or order mappings')
    alpha=data['risk_measure']['alpha'];assert data['risk_measure']['type']=='cvar' and 0<=alpha<1
    units=[];names=[];c=[];u=[];h=[]
    if 'scenario_samples' in data:
        params=data['scenario_samples'];rng=random.Random(params['seed']);assert params['count']==N and params['encoding']=='cloud_integer_tariffs_v1'
        for i,key in enumerate(om):
            cat=('up','flat','down')[i%3];assert key==cat+str(i);num=1 if cat=='down' else 2;units.append(num);c.extend(rng.randint(1,5) for j in range(num));u.extend(rng.randint(10,18) for j in range(num));h.extend((rng.randint(0,3),rng.randint(0,3)) for j in range(num))
    else:
        for name in om:
            s=data['scenarios'][name];orders=s['D2'];assert 1<=len(orders)<=2;units.append(len(orders));names.extend(orders)
            for order in orders:
                assert set(s['L_of_d'][order])==set(loc) and set(s['S_of_d'][order])==set(sup);c.append(s['c_d_t'][order][t[1]]);u.append(s['u_d'][order]);h.append([s['h_d_s'][order][i] for i in sup])
    if data.get('scenario_samples',{}).get('observed_tariff')=='ordered_market_quote_v1':
        # The posted deployment charge is observed before assigning each arriving order.
        quote=(np.arange(N,dtype=float)+0.5)/N
        c=np.asarray(c,float)+np.repeat(quote,units)
    counts=np.array(units,np.int32);omega=np.repeat(np.arange(N,dtype=np.int32),counts);start=np.r_[0,np.cumsum(counts,dtype=np.int32)[:-1]].astype(np.int32);nth=np.arange(len(omega))-start[omega];b=dict(d=d,loc=loc,sup=sup,t=t,om=om,orders=names,N=N,counts=counts,omega=omega,start=start,nth=nth,alpha=alpha,c=np.array(c,float),u=np.array(u,float),h=np.array(h,float),c1=np.array([[p['c_d_t'][i][j] for j in t] for i in d]),u1=np.array([p['u_d'][i] for i in d]),h1=np.array([[p['h_d_s'][i][j] for j in sup] for i in d]),build=np.array([p['b_l'][j] for j in loc]),rho=np.array([p['rho_1_l'][j] for j in loc]),cap=np.array([p['capacity_l'][j] for j in loc]),sigma=np.array([p['sigma_1_s'][j] for j in sup]),thru=np.array([p['delta_1_p_t'][sets['P'][0]][j] for j in t]),region=sets['P'][0]);return b

def explicit_cloud_scenarios(data):
    """Yield each sampled scenario in the original solver's input schema and order."""
    b=cloud_data(data)
    for k,key in enumerate(b['om']):
        begin=int(b['start'][k]);count=int(b['counts'][k]);orders=[key+'_'+str(j) for j in range(count)];loc=b['loc'];supplier=b['sup'];late=b['t'][1]
        yield key,dict(D2=orders,L_of_d={d:list(loc) for d in orders},S_of_d={d:list(supplier) for d in orders},c_d_t={d:{late:float(b['c'][begin+j])} for j,d in enumerate(orders)},u_d={d:float(b['u'][begin+j]) for j,d in enumerate(orders)},h_d_s={d:{v:float(b['h'][begin+j,h]) for h,v in enumerate(supplier)} for j,d in enumerate(orders)})

def cloud_pack(b):
    import numpy as np
    off=0;ix={}
    for k,shape in [('z1',(2,2,2)),('w1',(2,2)),('x',(2,)),('rho2',(2,)),('sigma2',(2,)),('delta2',()),('eta',()),('z2',(len(b['omega']),2)),('w2',(len(b['omega']),2)),('q',(b['N'],)),('excess',(b['N'],))]:
        sz=int(np.prod(shape));ix[k]=np.arange(off,off+sz,dtype=np.int32).reshape(shape);off+=sz
    return ix,off

def cloud_optimum(b,ix,nv):
    import numpy as np,itertools
    n=b['N'];d=len(b['omega']);valid=b['counts']==2;start=b['start'];axes=list(itertools.product(range(3),repeat=2));allcost=[];base=b['u'];options=np.c_[base,b['c'][:,None]+b['h']];second=np.minimum(start+1,d-1)
    for a,h in axes:
        ca=options[start,a]+np.where(valid,options[second,h],0);allcost.append(np.where(valid|(h==0),ca,np.inf))
    table=np.asarray(allcost);cache={};policy=[None,*itertools.product(range(2),repeat=3)];best=float('inf');bestdata=None
    for actions in itertools.product(policy,repeat=2):
        z=np.zeros((2,2,2));w=np.zeros((2,2))
        for i,sel in enumerate(actions):
            if sel is not None:l,t,s=sel;z[i,l,t]=1;w[i,s]=1
        slots=z.sum((0,1));lefts=b['sigma']-w.sum(0);occupy=z.sum((0,2));delta=b['thru'][1]-slots[1]
        if (z[:,:,0].sum(0)>b['rho']).any() or slots[0]>b['thru'][0] or delta<0 or min(lefts)<0:continue
        for x in itertools.product(*(range(int(c-r)+1) for c,r in zip(b['cap'],b['rho']))):
            rho=b['rho']+x-occupy
            if min(rho)<0:continue
            key=(min(2,int(delta),int(sum(rho))),min(2,int(lefts[0])),min(2,int(lefts[1])))
            if key not in cache:
                choices=np.array([i for i,a in enumerate(axes) if sum(j>0 for j in a)<=key[0] and a.count(1)<=key[1] and a.count(2)<=key[2]]);arg=choices[table[choices].argmin(0)];q=table[arg,np.arange(n)]; # Discrete CVaR minimizes at order statistic ceil(alpha*N).
                k=max(0,int(np.ceil(b['alpha']*n))-1);eta=float(np.partition(q,k)[k]);risk=eta+np.maximum(q-eta,0).sum()/((1-b['alpha'])*n);cache[key]=(risk,eta,arg,q)
            risk,eta,arg,q=cache[key];first=float((b['c1']*z.sum(1)).sum()+b['u1']@(1-z.sum((1,2)))+(b['h1']*w).sum()+b['build']@x);obj=first+risk
            if obj<best:best=obj;bestdata=(z.copy(),w.copy(),x,rho.copy(),lefts.copy(),delta,key)
    z1,w1,x,rho,sigma,delta,key=bestdata;risk,eta,arg,q=cache[key];sel=np.array(axes)[arg][b['omega'],b['nth']];placed=sel>0;v=np.zeros(nv);v[ix['z1']]=z1;v[ix['w1']]=w1;v[ix['x']]=x;v[ix['rho2']]=rho;v[ix['sigma2']]=sigma;v[ix['delta2']]=delta;v[ix['eta']]=eta;v[ix['q']]=q;v[ix['excess']]=np.maximum(0,q-eta);at=np.flatnonzero(placed);v[ix['w2'][at,sel[at]-1]]=1;prior=np.zeros(n,bool);prior[:]=placed[start];rank=np.where(b['nth']==0,0,prior[b['omega']].astype(int));v[ix['z2'][at,(rank[at]>=rho[0]).astype(int)]]=1;return v,float(best)

def cloud_matrix(b,ix,nv):
    import numpy as np
    from scipy import sparse
    z,w,x,r,s,dt,eta,Z,W,q,e=(ix[k] for k in ('z1','w1','x','rho2','sigma2','delta2','eta','z2','w2','q','excess'));N=b['N'];D=len(b['omega']);offset=0;rr=[];cc=[];vv=[];right=[];senses=[]
    def rows(n,rhs,sense):
        nonlocal offset
        ids=np.arange(offset,offset+n,dtype=np.int32);offset+=n;right.append(np.broadcast_to(rhs,(n,)));senses.append(np.full(n,sense,dtype='S1'));return ids
    def term(a,c,v=1):
        a,c,v=np.broadcast_arrays(a,c,v);rr.append(a.astype(np.int32,copy=False).ravel());cc.append(c.astype(np.int32,copy=False).ravel());vv.append(v.astype(float,copy=False).ravel())
    term(rows(2,1,'<')[:,None,None],z);a=rows(2,0,'=');term(a[:,None,None],z);term(a[:,None],w,-1);term(rows(1,b['thru'][0],'<'),z[:,:,0]);a=rows(1,b['thru'][1],'=');term(a,dt);term(a,z[:,:,1]);term(rows(2,b['rho'],'<')[:,None],z[:,:,0].T);a=rows(2,b['rho'],'=');term(a,r);term(a,x,-1);term(a[:,None,None],z.transpose(1,0,2));term(rows(2,b['cap']-b['rho'],'<'),x);a=rows(2,b['sigma'],'=');term(a,s);term(a[:,None],w.T)
    term(rows(D,1,'<')[:,None],Z);a=rows(D,0,'=');term(a[:,None],Z);term(a[:,None],W,-1);a=rows(N,0,'<');term(a[b['omega'],None],Z);term(a,dt,-1)
    for j in range(2):
        a=rows(N,0,'<');term(a[b['omega']],Z[:,j]);term(a,r[j],-1);a=rows(N,0,'<');term(a[b['omega']],W[:,j]);term(a,s[j],-1)
    a=rows(N,np.add.reduceat(b['u'],b['start']),'=');term(a,q);term(a[b['omega'],None],Z,(b['u']-b['c'])[:,None]);term(a[b['omega'],None],W,-b['h']);a=rows(N,0,'>');term(a,e);term(a,q,-1);term(a,eta);a=rows(1,-b['u1'].sum(),'=');term(a,z,(b['c1']-b['u1'][:,None])[:,None,:]);term(a,w,b['h1']);term(a,x,b['build']);term(a,eta);term(a,e,1/((1-b['alpha'])*N));term(a,nv,-1);matrix=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(offset,nv+1)).tocsc();return matrix,np.concatenate(right),np.concatenate(senses)

def cloud_export(b,ix,v):
    import numpy as np
    def assignments(index):
        a=v[index];return np.where(a.max(1)>.5,a.argmax(1),-1).tolist()
    f={k:v[ix[k]].tolist() for k in ('z1','w1','x','rho2','sigma2','delta2','eta','q','excess')};f.update(location_by_order=assignments(ix['z2']),supplier_by_order=assignments(ix['w2']));return f

def cloud_named(b,ix,nv,vals):
    import numpy as np
    a=np.zeros(nv);loc=b['loc'];sup=b['sup'];t=b['t'];p=b['region']
    for i,d in enumerate(b['d']):
        a[ix['z1'][i]]=[[vals[f'z1_{d}_{l}_{tt}'] for tt in t] for l in loc];a[ix['w1'][i]]=[vals[f'w1_{d}_{s}'] for s in sup]
    for k,ids in [('x',loc),('rho2',loc),('sigma2',sup)]:a[ix[k]]=[vals[f'{k}_{j}'] for j in ids]
    a[ix['delta2']]=vals[f'delta2_{p}_{t[1]}'];a[ix['eta']]=vals['cvar_eta'];a[ix['q']]=[vals[f'q_{s}'] for s in b['om']];a[ix['excess']]=[vals[f'cvar_excess_{s}'] for s in b['om']]
    compact=(not b['orders'] and len(vals)==nv and f"z2_{b['om'][0]}_{b['om'][0]}_0_{loc[0]}_{t[1]}" not in vals)
    for k,o in enumerate(b['omega']):
        om=b['om'][o]
        if compact:
            # Within each scenario the sample generator numbers its
            # own orders up0/up1, flat0/flat1, down0.
            category=('up','flat','down')[o%3]
            if om!=category+str(o):raise ValueError('Unrecognized grouped order family')
            d=category+str(b['nth'][k])
        else:d=b['orders'][k] if b['orders'] else om+'_'+str(b['nth'][k])
        a[ix['z2'][k]]=[vals[f'z2_{om}_{d}_{l}_{t[1]}'] for l in loc];a[ix['w2'][k]]=[vals[f'w2_{om}_{d}_{ss}'] for ss in sup]
    return a

def cloud_check(data,solution):
    import math,numpy as np
    b=cloud_data(data);ix,nv=cloud_pack(b);d=len(b['omega']);n=b['N'];raw=solution.get('decision_values',solution.get('variables'))
    if raw is not None:a=cloud_named(b,ix,nv,raw)
    else:
        f=solution['cloud_deployment'];a=np.zeros(nv)
        for k in ('z1','w1','x','rho2','sigma2','delta2','eta','q','excess'):
            val=np.asarray(f[k],float)
            if val.shape!=ix[k].shape:raise ValueError('Invalid '+k+' decision array shape')
            a[ix[k]]=val
        for k,key in [('z2','location_by_order'),('w2','supplier_by_order')]:
            v=np.asarray(f[key]);
            if v.shape!=(d,) or not np.isin(v,[-1,0,1]).all():raise ValueError('Invalid recourse '+key)
            idx=np.flatnonzero(v>=0);a[ix[k][idx,v[idx].astype(int)]]=1
    claims=[solution[key] for key in ('objective','objective_value') if key in solution]
    if not np.isfinite(a).all() or not all(type(v) in (float,int) and math.isfinite(v) for v in claims):raise ValueError('Nonfinite cloud decisions or objective')
    z,w,x,r,s,dt,eta,Z,W,q,e=(a[ix[k]] for k in ('z1','w1','x','rho2','sigma2','delta2','eta','z2','w2','q','excess'));bad={};peak=0
    def chk(group,error,eq=False):
        nonlocal peak
        x=np.asarray(error);v=float(np.abs(x).max(initial=0) if eq else x.max(initial=0));peak=max(peak,v)
        if v>1.e-5:bad[group]=v
    chk('nonnegative_first',-a[:ix['eta']]);chk('nonnegative_recourse',-a[int(ix['eta'])+1:]);chk('build_integer',x-np.rint(x),True)
    for name,V in [('first_placement',z),('first_supplier',w),('second_placement',Z),('second_supplier',W)]:chk(name+'_upper',V-1);chk(name+'_integer',V-np.rint(V),True)
    serve=z.sum((1,2));chk('first_assignment',serve-1);chk('first_supplier',serve-w.sum(1),True);chk('early_total',z[:,:,0].sum()-b['thru'][0]);chk('late_residual',dt+z[:,:,1].sum()-b['thru'][1],True);chk('early_location',z[:,:,0].sum(0)-b['rho']);chk('residual_location',r-b['rho']-x+z.sum((0,2)),True);chk('building_limit',x+b['rho']-b['cap']);chk('residual_supply',s-b['sigma']+w.sum(0),True);placed=Z.sum(1);chk('second_order',placed-1);chk('supplier_link',placed-W.sum(1),True);group=lambda V:np.add.reduceat(V,b['start'],axis=0);load=group(Z);chk('throughput',load.sum(1)-dt);chk('scenario_location',load-r);chk('scenario_supplier',group(W)-s);qc=group(b['c']*placed+b['u']*(1-placed)+(W*b['h']).sum(1));chk('scenario_cost',q-qc,True);chk('tail_shortfall',q-eta-e);computed=float((z*b['c1'][:,None,:]).sum()+b['u1']@(1-serve)+(w*b['h1']).sum()+x@b['build']+eta+e.sum()/((1-b['alpha'])*n))
    constraint_peak=peak
    for obj in claims:chk('objective',obj-computed,True)
    return dict(passed=not bad,max_constraint_violation=constraint_peak,constraint_tolerance=1.e-5,method='cloud_order_placement_shared_capacity_scenario_cost_and_CVaR_equations',variables=nv,constraints=14+2*d+7*n,max_violation=peak,violations=bad,objective_recomputed=computed)

def solve_cloud(data,limit=3600):
    import time,os,numpy as np,gurobipy as gp
    begin=time.monotonic();dl=min(begin+min(3600.,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=cloud_data(data);ix,nv=cloud_pack(b);initial,proof=cloud_optimum(b,ix,nv);mat,rhs,sense=cloud_matrix(b,ix,nv);lb=np.zeros(nv+1);lb[ix['eta']]=-gp.GRB.INFINITY;lb[-1]=proof-1e-8;ub=np.full(nv+1,gp.GRB.INFINITY);vt=np.full(nv+1,b'C');vt[ix['x']]=b'I'
    for k in ('z1','w1','z2','w2'):vt[ix[k]]=b'B';ub[ix[k]]=1
    c=np.zeros(nv+1);c[-1]=1;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv+1,numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,rhs,sense,lb,ub,vt;model.Params.Presolve=0;model.Params.MIPGap=1e-7;model.setAttr('Start',np.r_[initial,proof]);model.Params.TimeLimit=max(0,dl-time.monotonic()-12);model.optimize()
            if not model.SolCount:raise ValueError(f'No native cloud deployment incumbent; status {model.Status}')
            v=np.asarray(model.getAttr('X'));obj=float(model.ObjVal);bound=float(model.ObjBound);md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,remaining_gurobi_limit=model.Params.TimeLimit,total_solve_limit_seconds=min(limit,3600))
    md.update(source_variables=nv,source_constraints=14+2*len(b['omega'])+7*b['N'],
              reduced_model=md['actual_counts'],solver_seconds=md['runtime_seconds'])
    sol=dict(status='optimal' if abs(obj-proof)<=1e-6 else 'feasible_not_proven_optimal',objective_value=obj,best_bound=bound,mip_gap=abs(obj-bound)/max(1,abs(obj)),solver_metadata=md,optimality_certificate=dict(optimum=proof,method='Enumerate all early assignments, deferrals, supplier commitments, and row builds. For each residual capacity compute the minimum cost in every demand scenario and its empirical CVaR.'),cloud_deployment=cloud_export(b,ix,v));sol['validation']=cloud_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
