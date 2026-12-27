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

"""Parallel trips at real service times share depots, vehicle types, energy, and operating costs."""
def duty_reference(base,values):
    d=base['model_data'];paths=[];n=len(d['I']);end=n+1
    for w in d['W']:
        for k in d['K']:
            for i in d['I']:
                if values[f'x[{w},{k},0,{i}]']<=.5:continue
                path=[i]
                while values[f'x[{w},{k},{path[-1]},{end}]']<=.5:path.append(next(j for j in d['I'] if j>path[-1] and values[f'x[{w},{k},{path[-1]},{j}]']>.5))
                paths.append((w,k,path))
    if sorted(i for _,_,path in paths for i in path)!=d['I']:raise ValueError('Template duties do not partition the service')
    return paths

def duty_expand(base,values,copies,rng):
    import copy
    if copies<1:raise ValueError('At least one service per baseline duty')
    d=base['model_data'];paths=duty_reference(base,values);factors=[copies+rng.randint(0,min(3,copies//4)) for _ in paths];multiplicity={j:f for (_,_,path),f in zip(paths,factors) for j in path};org=[i for i in d['I'] for _ in range(multiplicity[i])];n=len(org);I=list(range(1,n+1));pairs=[(i,j) for i in I for j in I if j>i];s=dict(d,I=I)
    for name in ('departure','arrival'):s[name]={str(i):d[name][str(o)] for i,o in zip(I,org)}
    for name in ('peak','off_peak'):s[name]=[i for i,o in zip(I,org) if o in d[name]]
    s['fleet']={w:{k:0 for k in d['K']} for w in d['W']}
    for (w,k,path),f in zip(paths,factors):s['fleet'][w][k]+=f
    s['trip_energy']={k:{str(i):d['trip_energy'][k][str(o)] for i,o in zip(I,org)} for k in d['K']};s['start_energy']={w:{k:{str(i):d['start_energy'][w][k][str(o)] for i,o in zip(I,org)} for k in d['K']} for w in d['W']}
    def pair_map(flat):return {f'{i},{j}':(flat[f'{org[i-1]},{org[j-1]}'] if org[i-1]!=org[j-1] else 0.) for i,j in pairs}
    s['deadhead_time']=pair_map(d['deadhead_time']);s['deadhead_energy']={k:pair_map(d['deadhead_energy'][k]) for k in d['K']};out=dict(base,model_data=s,n=n,T=[dict(base['T'][o-1],id=i-1) for i,o in zip(I,org)],D=[dict(row,u=s['fleet'][str(row['id'])]) for row in base['D']],service_groups=org);return out,[(w,k,[j-1 for j in path],f) for (w,k,path),f in zip(paths,factors)]

def two_wave_timetable(base, departures, rng):
    import copy
    if departures<2:raise ValueError('At least two departures are required in each wave')
    source=base['model_data'];result=copy.deepcopy(base);d=result['model_data'];ids=source['I']
    representatives=[ids[0],ids[-1]];n=2*departures
    groups=[0]*departures+[1]*departures
    result.update(n=n,service_groups=[g+1 for g in groups],two_wave_timetable='time-distinct-depot-duty-v1')
    d['I']=list(range(1,n+1));d['peak']=d['I'][:];d['off_peak']=[]
    start=rng.randint(375,420);gap=rng.randint(455,480)
    d['departure']={};d['arrival']={};result['T']=[]
    for i,g in enumerate(groups,1):
        original=representatives[g];duration=source['arrival'][str(original)]-source['departure'][str(original)]
        t=start+g*gap+8*((i-1)%departures)/departures
        d['departure'][str(i)]=t;d['arrival'][str(i)]=t+duration
        result['T'].append(dict(base['T'][original-1],id=i-1,t_a=t-360,t_d=t+duration-360))
    for key in ('trip_energy','start_energy'):
        def repeat(v):return {str(i):v[str(representatives[g])] for i,g in enumerate(groups,1)}
        d[key]=({k:repeat(source[key][k]) for k in d['K']} if key=='trip_energy' else
                {w:{k:repeat(source[key][w][k]) for k in d['K']} for w in d['W']})
    categories=len(d['W'])*len(d['K']);capacity=(departures+categories-1)//categories+max(1,departures//30)
    d['fleet']={w:{k:capacity for k in d['K']} for w in d['W']}
    result['D']=[dict(row,u=d['fleet'][str(row['id'])]) for row in base['D']]
    crossing=f'{representatives[0]},{representatives[1]}'
    d['wave_deadhead']={'time':source['deadhead_time'][crossing],
                        'energy':{k:source['deadhead_energy'][k][crossing] for k in d['K']},
                        'same_wave_time':0.,'same_wave_energy':0.}
    d.pop('deadhead_time');d.pop('deadhead_energy')
    return result

def wave_parameter_arrays(d,i,j,types):
    import numpy as np
    n=len(d['I']);half=n//2;cross=(i<half)&(j>=half);recipe=d['wave_deadhead']
    dt=np.where(cross,recipe['time'],recipe['same_wave_time'])
    dh=np.array([np.where(cross,recipe['energy'][k],recipe['same_wave_energy']) for _,k in types])
    return dh,dt

def validate_wave_prices(group,gap,i,j,dt,dh,ban,E,sigma):
    import numpy as np
    cross=group[i]!=group[j]
    if len(np.unique(group))!=2 or not np.any(cross) or np.max(gap[~cross])>=0:
        raise ValueError('Simultaneous-wave trips may not be chained')
    if np.min(gap[cross])*sigma<np.max(E) or np.ptp(dt[cross])>1e-9 or np.any(np.ptp(dh[:,cross],axis=1)>1e-9) or np.any(ban[:,cross]):
        raise ValueError('Different physical headways must allow every charge from the original SOC domain')

def match_individual_trips(b,patterns,counts,lower,env,deadline):
    import gurobipy as gp,numpy as np,time
    from scipy import sparse
    n=b['n'];m=n//2;pat_lengths=[];rows=[];cols=[];values=[];warm=[];offset=0
    grouped=[list(reversed(np.flatnonzero(b['group']==t))) for t in (0,1)]
    for p,count in zip(patterns,counts):
        path=p['path'];k=p['type'];size=m**len(path);indices=np.arange(offset,offset+size,dtype=np.int32)
        if len(path)==2:
            early=np.repeat(np.arange(m,dtype=np.int32),m);late=m+np.tile(np.arange(m,dtype=np.int32),m)
            rows.extend([early,late]);cols.extend([indices,indices]);values.extend([np.ones(size),np.ones(size)])
        else:
            rows.append(np.arange(m,dtype=np.int32)+path[0]*m);cols.append(indices);values.append(np.ones(size))
        rows.extend([np.full(size,n+k,dtype=np.int32),np.full(size,n+b['V'],dtype=np.int32)])
        cols.extend([indices,indices]);values.extend([np.ones(size),np.full(size,-p['cost'])])
        x=np.zeros(size)
        for _ in range(count):
            ids=[grouped[g].pop() for g in path];pos=ids[0]*m+ids[1]-m if len(ids)==2 else ids[0]%m
            x[pos]=1.
        warm.append(x);pat_lengths.append(size);offset+=size
    assert all(not q for q in grouped)
    nr=n+b['V']+1;nv=offset+1;rows.append(np.array([nr-1]));cols.append(np.array([nv-1]));values.append(np.ones(1))
    A=sparse.coo_matrix((np.concatenate(values),(np.concatenate(rows),np.concatenate(cols))),shape=(nr,nv)).tocsc()
    del rows,cols,values
    warm_cost=sum(p['cost']*n0 for p,n0 in zip(patterns,counts));objective=np.zeros(nv);objective[-1]=1.
    with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=objective,lb=np.r_[np.zeros(offset),lower-1e-7],
            ub=np.r_[np.ones(offset),gp.GRB.INFINITY],vtype=np.r_[np.full(offset,b'B'),[b'C']],rhs=np.r_[np.ones(n),b['cap'],0.],
            sense=np.r_[np.full(n,b'='),np.full(b['V'],b'<'),[b'=']],constr_csc=(A.data,A.indices,A.indptr)) as model:
        model.setAttr('Start',np.r_[np.concatenate(warm),warm_cost]);del A,warm
        model.Params.MIPGap=0.;model.Params.MIPGapAbs=1e-6;model.Params.Presolve=0
        model.Params.TimeLimit=max(0.,deadline-time.monotonic()-15);model.optimize()
        if not model.SolCount:raise ValueError(f'Individual trip cover returned no native solution ({model.Status})')
        x=np.asarray(model.getAttr('X'));md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
            nonzeros=model.NumNZs,runtime_seconds=model.Runtime,returned_native_incumbent=True,native_objective=model.ObjVal,native_bound=model.ObjBound,
            peak_allocated_GB=model.MaxMemUsed,remaining_gurobi_limit=model.Params.TimeLimit)
    offset=0;selected=[]
    for p,size in zip(patterns,pat_lengths):
        used=np.flatnonzero(x[offset:offset+size]>.5);offset+=size
        selected.append([[int(i)//m,m+int(i)%m] for i in used] if len(p['path'])==2 else [[p['path'][0]*m+int(i)] for i in used])
    return selected,md

def solve_wave_duties(raw,limit=3600):
    import gurobipy as gp,numpy as np,os,time
    begin=time.monotonic();limit=min(float(limit),3600);deadline=min(begin+limit,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    b=duty_data(raw);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.getenv('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start();patterns=duty_patterns(b,env,deadline);counts,lower,cover=duty_cover(b,patterns,env,deadline)
        match,md=match_individual_trips(b,patterns,counts,lower,env,deadline)
    complete=duty_lift(b,patterns,[len(q) for q in match],scheduled=match)
    cost=float(duty_objective(b,complete).sum());a=duty_pack(complete);del complete
    md.update(host_memory=mem,total_solve_limit_seconds=limit,native_model_scope='All physically eligible individual bus-duty choices, including every pair and singleton with each available depot/type, after exact Gurobi pricing of the battery state and charge variables.')
    sol=dict(status='optimal' if abs(cost-lower)<=1e-6 else 'feasible_not_proven_optimal',objective=cost,objective_value=cost,
             best_bound=lower,mip_gap=abs(cost-lower)/max(1.,abs(cost)),electric_duties=a,solver_metadata=md,
             optimality_certificate=dict(lower_bound=lower,duty_cover=cover,method='Time-distinct departures inside either wave cannot follow each other. Every cross-wave gap admits even a full charge. Exact original piecewise-linear duty prices and fleet capacities therefore apply to each concrete trip match.'))
    sol['validation']=duty_check(raw,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol


def duty_data(raw):
    import numpy as np
    d=raw['model_data'];I=d['I'];n=len(I);W=d['W'];K=d['K'];types=[(w,k) for w in W for k in K];v=len(types);i,j=np.triu_indices(n,1);P=len(i);ix=np.full((n,n),-1,np.int32);ix[i,j]=np.arange(P)
    if I!=list(range(1,n+1)):raise ValueError('Source trip numbering must cover 1 through N')
    org=raw.get('service_groups',I);groups,group=np.unique(org,return_inverse=True);rep=np.array([np.flatnonzero(group==g)[0] for g in range(len(groups))]);lo=np.array([d['types'][k]['SOC_min'] for w,k in types]);hi=np.array([d['types'][k]['SOC_max'] for w,k in types]);bins=np.array([[c['lower'],c['upper'],c['cost']] for c in d['bins']]);E=np.array([d['types'][k]['E'] for w,k in types]);fixed=np.array([d['types'][k]['fixed_cost'] for w,k in types]);D=np.array([d['departure'][str(y)] for y in I]);A=np.array([d['arrival'][str(y)] for y in I]);te=np.array([[d['trip_energy'][k][str(y)] for y in I] for w,k in types]);start=np.array([[d['start_energy'][w][k][str(y)] for y in I] for w,k in types])
    if raw.get('two_wave_timetable')=='time-distinct-depot-duty-v1':
        dh,dt=wave_parameter_arrays(d,i,j,types)
    else:
        dh=np.array([[d['deadhead_energy'][k][f'{u+1},{v+1}'] for u,v in zip(i,j)] for w,k in types]);dt=np.array([d['deadhead_time'][f'{u+1},{v+1}'] for u,v in zip(i,j)])
    off_peak=np.isin(np.arange(1,n+1),d['off_peak']);peak=np.isin(np.arange(1,n+1),d['peak']);ban=np.array([(k==d['single_type'])&off_peak[i]&peak[j] for w,k in types]);gap=D[j]-A[i]-d['theta']-dt
    if 'service_groups' in raw:
        if len(group)!=n or np.any(np.diff(group)<0):raise ValueError('Services must follow departure-group order')
        rr=rep[group]
        if np.any(te!=te[:,rr]) or np.any(start!=start[:,rr]) or (not raw.get('two_wave_timetable') and (np.any(D!=D[rr]) or np.any(A!=A[rr]))):raise ValueError('Service characteristics must match their declared departure group')
        same=group[i]==group[j];diff=~same;first=ix[rr[i[diff]],rr[j[diff]]]
        if raw.get('two_wave_timetable'):
            validate_wave_prices(group,gap,i,j,dt,dh,ban,E,d['sigma'])
        elif np.any(gap[same]>=0) or np.any(gap[diff]!=gap[first]) or np.any(dh[:,diff]!=dh[:,first]) or np.any(ban[:,diff]!=ban[:,first]):raise ValueError('Departure-group arc parameters must agree, and parallel simultaneous trips may not be chained')
    return dict(d=d,n=n,V=v,types=types,i=i,j=j,P=P,pair=ix,E=E,lo=lo,hi=hi,bin=bins,B=len(bins),fixed=fixed,te=te,start=start,dh=dh,dt=dt,gap=gap,ban=ban,M=d['M2'],M1=d['M1'],sigma=d['sigma'],beta=d['beta'],cap=np.array([d['fleet'][w][k] for w,k in types]),group=group,rep=rep,frequency=np.bincount(group))

def duty_layout(b):
    import numpy as np
    n=b['n'];P=b['P'];V=b['V'];B=b['B'];ix={};off=0
    for k,shape in [('start',(V,n)),('end',(V,n)),('arc',(V,P)),('before',(V,n)),('after',(V,n)),('charge',(V,P)),('delta',(V,P)),('time',(V,P))]+[(name+suf,(V,n if name in ('trip','initial') else P,B)) for name in ('trip','initial','charge_bins','deadhead') for suf in ('','_flag')]:
        cnt=int(np.prod(shape));ix[k]=np.arange(off,off+cnt,dtype=np.int32).reshape(shape);off+=cnt
    return ix,off

def duty_overlap(upper,lower,bins):
    import numpy as np
    return np.maximum(0,np.minimum(upper[...,None],bins[:,1])-np.maximum(lower[...,None],bins[:,0]))

def duty_patterns(b,env,deadline):
    import numpy as np,gurobipy as gp,time
    rep=b['rep'];rr=b['pair'];V=b['V'];bins=b['bin'];H=len(rep);B=b['B'];patterns=[];cut=np.r_[bins[:,0],bins[-1,1]]
    if abs(cut[0])>1e-10 or abs(cut[-1]-1)>1e-10 or np.any(abs(bins[:-1,1]-bins[1:,0])>1e-9):raise ValueError('Full ordered SOC partition required')
    for k in range(V):
        if b['cap'][k]<=0:continue
        E=b['E'][k];lo=b['lo'][k]*E;hi=b['hi'][k]*E;cs=bins[:,2];f=np.r_[0,np.cumsum(np.diff(cut)*E*cs)];allp=[]
        def extend(path):
            allp.append(path);a=rep[path[-1]]
            for j in range(path[-1]+1,H):
                e=rr[a,rep[j]]
                if e>=0 and b['gap'][e]>=-1e-10 and not b['ban'][k,e]:extend(path+[j])
        for j in range(H):extend([j])
        for path in allp:
            idx=rep[path];L=len(path);edges=[rr[a,j] for a,j in zip(idx,idx[1:])]
            with gp.Model('one complete duty and its SOC degradation accounting',env=env) as m:
                m.Params.MIPGap=0;m.Params.TimeLimit=max(0,deadline-time.monotonic()-10);before=m.addVars(L,lb=lo,ub=hi);after=m.addVars(L,lb=lo,ub=hi);m.addConstr(before[0]==hi-b['start'][k,idx[0]]);charge=m.addVars(L-1);objective=gp.LinExpr(float(b['fixed'][k]))
                def energy_cost(v):
                    z=m.addVar(lb=-gp.GRB.INFINITY);m.addGenConstrPWL(v,z,(cut*E).tolist(),f.tolist());return z
                for pos,trip in enumerate(idx):
                    m.addConstr(after[pos]==before[pos]-b['te'][k,trip]);objective+=energy_cost(before[pos])-energy_cost(after[pos])
                for pos,e in enumerate(edges):
                    top=m.addVar(ub=E);m.addConstr(top==before[pos+1]+b['dh'][k,e]);m.addConstr(top==after[pos]+charge[pos]);m.addConstr(charge[pos]<=min(b['M'],b['sigma']*b['gap'][e]));objective+=2*energy_cost(top)-energy_cost(before[pos+1])-energy_cost(after[pos])+b['beta']*charge[pos]
                m.setObjective(objective);m.optimize()
                if m.Status==3:continue
                if m.Status!=2:raise ValueError('Duty pricing did not reach an exact certificate')
                patterns.append(dict(type=k,path=path,lower=float(m.ObjBound),cost=float(m.ObjVal),before=[before[i].X for i in range(L)],after=[after[i].X for i in range(L)],charge=[charge[i].X for i in range(L-1)]))
    return patterns

def duty_cover(b,patterns,env,deadline):
    import gurobipy as gp,time
    with gp.Model('common depot fleet duty cover',env=env) as m:
        v=m.addVars(len(patterns),vtype='I');m.Params.MIPGap=0;m.Params.TimeLimit=max(0,deadline-time.monotonic()-10)
        for i,n in enumerate(b['frequency']):m.addConstr(gp.quicksum(v[j] for j,s in enumerate(patterns) if i in s['path'])==int(n))
        for k,lim in enumerate(b['cap']):m.addConstr(gp.quicksum(v[j] for j,s in enumerate(patterns) if k==s['type'])<=lim)
        m.setObjective(gp.quicksum(v[j]*s['lower'] for j,s in enumerate(patterns)));m.optimize()
        if not m.SolCount:raise ValueError('No integral fleet duty cover')
        return [round(v[j].X) for j in range(len(patterns))],float(m.ObjBound),dict(raw_status=m.Status,runtime_seconds=m.Runtime,patterns=len(patterns))

def duty_lift(b,patterns,counts,scheduled=None):
    import numpy as np
    ix,_=duty_layout(b);a={k:np.zeros(j.shape) for k,j in ix.items()};pool=[list(reversed(np.flatnonzero(b['group']==g))) for g in range(len(b['rep']))];a['before'][:]=a['after'][:]=(b['hi']*b['E'])[:,None];i=b['i'];j=b['j'];B=b['bin'];E=b['E'][:,None]
    for pattern_index,(pat,number) in enumerate(zip(patterns,counts)):
        k=pat['type']
        for unit in range(number):
            ids=[pool[g].pop() for g in pat['path']] if scheduled is None else scheduled[pattern_index][unit];a['start'][k,ids[0]]=1;a['end'][k,ids[-1]]=1;a['before'][k,ids]=pat['before'];a['after'][k,ids]=pat['after']
            for idx,(s,t) in enumerate(zip(ids,ids[1:])):
                e=b['pair'][s,t];a['arc'][k,e]=1;a['charge'][k,e]=a['delta'][k,e]=max(0.,pat['charge'][idx]);a['time'][k,e]=a['charge'][k,e]/b['sigma']
    if scheduled is None and any(pool):raise ValueError('Uncovered scheduled service')
    a['trip']=duty_overlap(a['before']/E,a['after']/E,B);a['initial']=duty_overlap(np.broadcast_to(b['hi'][:,None],a['before'].shape),a['before']/E,B)*a['start'][...,None];a['charge_bins']=duty_overlap((a['before'][:,j]+b['dh'])/E,a['after'][:,i]/E,B)*a['arc'][...,None];a['deadhead']=duty_overlap((a['before'][:,j]+b['dh'])/E,a['before'][:,j]/E,B)*a['arc'][...,None]
    for k in ('trip','initial','charge_bins','deadhead'):a[k+'_flag']=(a[k]>1e-10).astype(float)
    return a

def duty_matrix(b,bound):
    import numpy as np
    from scipy import sparse
    ix,nv=duty_layout(b);start,end,x,be,af,ch,de,tm=list(ix.values())[:8];V,n,P,B=b['V'],b['n'],b['P'],b['B'];i,j=b['i'],b['j'];ts=(V,n);ps=(V,P);u,E=b['hi'][:,None]*b['E'][:,None],b['E'][:,None];M,M1=b['M'],b['M1'];dh=b['dh'];vis=np.arange(nv,nv+V*n,dtype=np.int32).reshape(ts);part=np.arange(nv+V*n,nv+V*n+V,dtype=np.int32);total=nv+V*n+V;nr=0;rr=[];cc=[];vv=[];rhs=[];sense=[]
    def row(shape,r,s,*terms):
        nonlocal nr
        count=int(np.prod(shape));ids=np.arange(nr,nr+count,dtype=np.int32).reshape(shape);nr+=count;rhs.append(np.broadcast_to(r,shape).ravel());sense.append(np.full(count,s,'S1'))
        for col,val,*how in terms:
            rs=ids[:,how[1]] if how and how[0]=='at' else ids[...,None] if how else ids;ii,jj,vals=np.broadcast_arrays(rs,col,val);rr.append(ii.ravel());cc.append(jj.ravel());vv.append(vals.astype(float,copy=False).ravel())
    row((V,),b['cap'],'<',(start,1,1));row((V,),b['cap'],'<',(end,1,1));row(ts,0,'=',(vis,1),(end,-1),(x,-1,'at',i));row(ts,0,'=',(vis,1),(start,-1),(x,-1,'at',j));row(ts,u+M-b['start'],'<',(be,1),(start,M));row(ts,u-M-b['start'],'>',(be,1),(start,-M));row(ts,0,'=',(be,1),(af,-1),(vis,-b['te']))
    row(ps,b['gap']+M1,'<',(tm,1),(x,M1));row(ps,-M,'>',(be[:,j],1),(af[:,i],-1),(tm,-b['sigma']),(x,dh-M));row(ps,M,'<',(be[:,j],1),(af[:,i],-1),(tm,-b['sigma']),(x,dh+M));row(ps,0,'=',(ch,1),(tm,-b['sigma']));row(ps,M,'<',(ch,1),(be[:,j],-1),(af[:,i],1),(x,M-dh));row(ps,-M,'>',(ch,1),(be[:,j],-1),(af[:,i],1),(x,-M-dh));row(ps,0,'<',(ch,1),(x,-M));row(ps,0,'<',(de,1),(ch,-1));row(ps,-M,'>',(de,1),(ch,-1),(x,-M));idx=x[b['ban']];row((len(idx),),0,'=',(idx,1));row((n,),1,'=',(vis.T,1,1))
    bot,top,cost=b['bin'].T;width=top-bot
    for name in ('trip','initial','charge_bins','deadhead'):
        mass=ix[name];flag=ix[name+'_flag'];ts0=mass.shape[:-1];sh=mass.shape;act=start if name=='initial' else x;E3=E[...,None]
        terms=([(be,-1),(af,1)] if name=='trip' else [(start,-b['start'])] if name=='initial' else [(ch,-1)] if name=='charge_bins' else [(x,-dh)]);row(ts0,0,'=',(mass,E3,1),*terms);row(sh,0,'<',(mass,1),(flag,-width))
        if name=='initial':row(sh,1-bot+b['hi'][:,None,None],'<',(mass,1),(flag,1))
        else:
            col=be if name=='trip' else be[:,j];inc=0 if name=='trip' else dh[...,None]/E3;row(sh,1-bot+inc,'<',(mass,1),(flag,1),(col[...,None],-1/E3))
        col=af if name=='trip' else be if name=='initial' else af[:,i] if name=='charge_bins' else be[:,j];row(sh,1+top,'<',(mass,1),(flag,1),(col[...,None],1/E3))
        if name!='trip':row(sh,0,'<',(flag,1),(act[...,None],-1))
    terms=[(start,-b['fixed'][:,None],1),(de,-b['beta'],1),(part,1)]
    for name in ('trip','charge_bins','deadhead'):
        ids=ix[name];terms.append((ids.reshape(V,-1),-np.broadcast_to(b['E'][:,None,None]*cost,ids.shape).reshape(V,-1),1))
    row((V,),0,'=',*terms);row((1,),0,'=',(total,1),(part,-1,1));lb=np.zeros(total+1);ub=np.full(total+1,np.inf);vt=np.full(total+1,b'C');obj=np.zeros(total+1);obj[-1]=1;lb[total]=max(0,bound-1e-7)
    for name,idv in ix.items():
        if name in ('start','end','arc') or name.endswith('_flag'):vt[idv]=b'B';ub[idv]=1
    lb[be]=lb[af]=b['lo'][:,None]*E;ub[be]=ub[af]=u;A=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,total+1)).tocsc();return ix,A,np.concatenate(rhs),np.concatenate(sense),obj,lb,ub,vt

def duty_read(b,sol):
    import numpy as np
    ix,_=duty_layout(b);dv=sol.get('decision_values',sol.get('variables'));a={};n=b['n']
    if dv is not None:
        a={k:np.zeros(j.shape,float) for k,j in ix.items()}
        for k,(w,t) in enumerate(b['types']):
            for i in range(n):
                j=i+1;a['start'][k,i]=dv[f'x[{w},{t},0,{j}]'];a['end'][k,i]=dv[f'x[{w},{t},{j},{n+1}]'];a['before'][k,i]=dv[f'ebar[{w},{t},{j}]'];a['after'][k,i]=dv[f'e[{w},{t},{j}]']
                for label in ('trip','initial'):
                    for suffix in ('','_flag'):a[label+suffix][k,i]=[dv[f'{label}_{w}_{t}_{j}{suffix}[{h}]'] for h in range(b['B'])]
            for e,(i,j) in enumerate(zip(b['i']+1,b['j']+1)):
                for name,stem in [('arc','x'),('charge','e_charge'),('delta','delta_e'),('time','t_charge')]:a[name][k,e]=dv[f'{stem}[{w},{t},{i},{j}]']
                for key,st in [('charge_bins','charge'),('deadhead','deadhead')]:
                    for suf in ('','_flag'):a[key+suf][k,e]=[dv[f'{st}_{w}_{t}_{i}_{j}{suf}[{h}]'] for h in range(b['B'])]
    else:
        for k,j in ix.items():
            v=sol['electric_duties'][k]
            if isinstance(v,dict):
                if set(v)!={'size','indices','values'} or v['size']!=j.size:raise ValueError('Malformed sparse duty array '+k)
                idx=np.asarray(v['indices']);vals=np.asarray(v['values'],float)
                if idx.ndim!=1 or vals.shape!=idx.shape or (len(idx) and (idx.dtype.kind not in 'iu' or idx.min()<0 or idx.max()>=j.size or len(np.unique(idx))!=len(idx))):raise ValueError('Invalid duty sparse indices '+k)
                a[k]=np.zeros(j.size,float);a[k][idx.astype(int)]=vals;a[k]=a[k].reshape(j.shape)
            else:a[k]=np.asarray(v,float)
    if any(v.shape!=ix[k].shape or not np.isfinite(v).all() for k,v in a.items()):raise ValueError('Invalid duty array')
    return a

def duty_objective(b,a):
    import numpy as np
    kcost=a['start'].sum(1)*b['fixed']+a['delta'].sum(1)*b['beta']
    for k in ('trip','charge_bins','deadhead'):kcost+=np.sum(a[k]*b['bin'][:,2],axis=(1,2))*b['E']
    return kcost

def _check_reported_objective(candidate, report, tolerance=1e-5):
    """Compare optional score claims only after the complete decision audit."""
    import math
    from numbers import Real

    if "objective_recomputed" not in report:
        return report
    actual = report["objective_recomputed"]
    if not math.isfinite(actual):
        return dict(passed=False, error="Nonfinite objective from decision replay")
    report["feasibility_passed"] = bool(report["passed"])
    report["objective_checked"] = True
    # A flat numeric template may be wrapped as decision_values by the adapter.
    for source in (candidate, candidate.get("decision_values")):
        if not isinstance(source, dict):
            continue
        for key in ("objective_value", "objective"):
            if key not in source:
                continue
            value = source[key]
            try:
                valid = isinstance(value, Real) and not isinstance(value, bool) and math.isfinite(value)
                error = abs(actual - value) if valid else None
            except (OverflowError, TypeError):
                error = None
            if error is None or not math.isfinite(error) or error > tolerance:
                report.update(passed=False, reported_objective_verified=False,
                              reason=f"Reported {key} differs from the recomputed objective"
                              if error is not None else f"Invalid reported {key}")
                if error is not None and math.isfinite(error):
                    report["objective_error"] = float(error)
                return report
            report["reported_objective_verified"] = True
            report["objective_error"] = max(report.get("objective_error", 0), float(error))
    return report


def duty_check(raw,sol):
    return _check_reported_objective(sol, _audit_duty_check(raw,sol))


def _audit_duty_check(raw,sol):
    import numpy as np,math
    b=duty_data(raw);a=duty_read(b,sol);ix,nv=duty_layout(b);V,n,P,B=b['V'],b['n'],b['P'],b['B'];i,j=b['i'],b['j'];st,en,x,be,af,ch,de,tm=(a[k] for k in list(ix)[:8]);E=b['E'][:,None];M=b['M'];dh=b['dh'];lo=b['lo'][:,None]*E;hi=b['hi'][:,None]*E;peak=0;bad={};nr=0
    def ck(k,r,count=True):
        nonlocal peak,nr
        z=np.asarray(r);v=float(z.max(initial=0));peak=max(peak,v)
        if count:nr+=z.size
        if v>1e-5:bad[k]=v
    for k,v in a.items():
        ck(k+'_lower',-v,False)
        if k in ('start','end','arc') or k.endswith('_flag'):ck(k+'_integral',abs(v-np.rint(v)),False);ck(k+'_upper',v-1,False)
    for k,v in [('before',be),('after',af)]:ck(k+'_soc',np.maximum(lo-v,v-hi),False)
    incoming=st+np.array([np.bincount(j,weights=row,minlength=n) for row in x]);visit=en+np.array([np.bincount(i,weights=row,minlength=n) for row in x]);ck('fleet_starts',st.sum(1)-b['cap']);ck('fleet_returns',en.sum(1)-b['cap']);ck('trip_flow',abs(visit-incoming));ck('trip_covered',abs(incoming.sum(0)-1));ck('initial_energy_lower',M*(st-1)+b['start']-hi+be);ck('initial_energy_upper',hi-be-M*(1-st)-b['start']);ck('trip_energy',abs(be-af-b['te']*visit));ck('connection_time',b['M1']*(x-1)-b['gap']+tm);ck('link_SOC_lower',M*(x-1)+b['sigma']*tm-x*dh-be[:,j]+af[:,i]);ck('link_SOC_upper',be[:,j]-af[:,i]-M*(1-x)-b['sigma']*tm+x*dh);ck('charge_rate',abs(ch-b['sigma']*tm));v=ch-be[:,j]+af[:,i]-x*dh;ck('charge_link_upper',v-M*(1-x));ck('charge_link_lower',-M*(1-x)-v);ck('inactive_charge',ch-M*x);ck('effective_charge_upper',de-ch);ck('effective_charge_lower',ch-M*(1-x)-de);ck('blocked_peak',abs(x[b['ban']]));bot,top,cost=b['bin'].T
    for k in ('trip','initial','charge_bins','deadhead'):
        soc=a[k];flag=a[k+'_flag'];total=(be-af)/E if k=='trip' else b['start']*st/E if k=='initial' else ch/E if k=='charge_bins' else dh*x/E;upper=be/E if k=='trip' else np.broadcast_to(b['hi'][:,None],be.shape) if k=='initial' else (be[:,j]+dh)/E;lower=af/E if k=='trip' else be/E if k=='initial' else af[:,i]/E if k=='charge_bins' else be[:,j]/E;ck(k+'_total',abs(soc.sum(2)-total));ck(k+'_width',soc-(top-bot)*flag);ck(k+'_top',soc-upper[...,None]+bot-1+flag);ck(k+'_bottom',soc-top+lower[...,None]-1+flag)
        if k!='trip':ck(k+'_active',flag-(st if k=='initial' else x)[...,None])
    v=float(duty_objective(b,a).sum())
    return dict(passed=not bad,max_violation=peak,violations=bad,variables=nv,constraints=nr,objective_recomputed=v,method='Original fleet, unit trip coverage, arcs, conditional energy, charging, blocked peak service and every degradation SOC mass and activation inequality.')

def duty_pack(a):
    import numpy as np
    out={}
    for k,v in a.items():
        j=np.flatnonzero(v)
        out[k]=dict(size=v.size,indices=j.tolist(),values=v.ravel()[j].tolist()) if len(j)*3<v.size else v.tolist()
    return out

def duty_solve(raw,limit=3600):
    if raw.get("two_wave_timetable")=="time-distinct-depot-duty-v1":return solve_wave_duties(raw,limit)
    import numpy as np,gurobipy as gp,os,time
    start=time.monotonic();deadline=min(start+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=duty_data(raw);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start();patterns=duty_patterns(b,env,deadline);counts,lo,md0=duty_cover(b,patterns,env,deadline);warm=duty_lift(b,patterns,counts);cost=duty_objective(b,warm);chk=duty_check(raw,dict(electric_duties=warm,objective=float(cost.sum())))
        if not chk['passed']:raise ValueError(chk)
        ix,A,rhs,senses,c,lb,ub,vt=duty_matrix(b,lo)
        with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=senses,rhs=rhs,constr_csc=(A.data,A.indices,A.indptr)) as m:
            del A,rhs,senses,lb,ub,vt;n=b['n'];V=b['V'];vals=np.zeros(len(c))
            for k,idx in ix.items():vals[idx]=warm[k]
            visit=warm['end']+np.array([np.bincount(b['i'],weights=row,minlength=n) for row in warm['arc']]);nv=len(c)-V*n-V-1;vals[nv:nv+V*n]=visit.ravel();vals[-V-1:-1]=cost;vals[-1]=cost.sum();m.setAttr('Start',vals);m.Params.Presolve=0;m.Params.MIPGap=0;m.Params.MIPGapAbs=1e-6;m.Params.TimeLimit=max(0,deadline-time.monotonic()-15);m.optimize()
            if not m.SolCount:raise ValueError(f'No full battery-degradation schedule; status {m.Status}')
            v=np.array(m.getAttr('X'));value=float(m.ObjVal);bound=float(m.ObjBound);md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),runtime_seconds=m.Runtime,nonzeros=m.NumNZs,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,remaining_gurobi_limit=m.Params.TimeLimit,relative_tolerance=m.Params.MIPGap,absolute_tolerance=m.Params.MIPGapAbs,total_solve_limit_seconds=min(3600,limit),returned_native_incumbent=True)
    a={k:v[j] for k,j in ix.items()};sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective=value,objective_value=value,best_bound=bound,mip_gap=abs(value-bound)/max(1,abs(value)),electric_duties=duty_pack(a),solver_metadata=md,optimality_certificate=dict(lower_bound=lo,duty_cover=md0,method='A vehicle follows time-increasing trips with identical service characteristics within a departure group. Price each feasible depot/type duty with the original charge and SOC degradation integrals and solve an integer cover of every service frequency and calibrated fleet limit. Lift its routes to concrete buses, keeping all cross-group choices in the full model.'));sol['validation']=duty_check(raw,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def duty_reference_audit(raw,paths,values):
    b=duty_data(raw);patterns=[];counts=[]
    for w,k,path,f in paths:
        ids=[i+1 for i in path];v=b['types'].index((w,k));patterns.append(dict(type=v,path=path,before=[values[f'ebar[{w},{k},{i}]'] for i in ids],after=[values[f'e[{w},{k},{i}]'] for i in ids],charge=[values[f'e_charge[{w},{k},{i},{j}]'] for i,j in zip(ids,ids[1:])]));counts.append(f)
    a=duty_lift(b,patterns,counts);report=duty_check(raw,dict(electric_duties=a,objective=duty_objective(b,a).sum()))
    if not report['passed']:raise ValueError(report)
    return report
