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

"""Exact two-zone market with common electricity prices, reserves and two transfer facets."""
def paired_market(n,rng):
    price=[rng.randint(10,20),rng.randint(35,50)];transfer=rng.randint(3,7)
    demand=[rng.randint(8,15) for _ in range(2*n)];curtailment=[price[1]+rng.randint(5,20) for _ in range(2*n)]
    market=dict(pairs_per_zone=n,energy_prices=price,transfer_limit=transfer,demand=demand,curtailment_price=curtailment)
    flexible=n>=250_000
    if flexible:
        market.update(energy_offer_factor=2.,area_reserve_requirement=n/2.)
    witness=dict(accepted_energy=.5 if flexible else 1.,accepted_reserve=.5 if flexible else 1.,curtailed_load=0,
                 curtailed_reserve=0,export=[transfer,-transfer],zonal_prices=price)
    data=dict(paired_market=market,metadata=dict(seed=0,size='large',scale=n))
    return data,witness,dict(projection_proof='Two parallel lines of equal susceptance have precisely the two transfer limits after either outage. Each nodal load exceeds that limit and each zone has at least two available real-time generators.',binding_generator_capacities=0 if flexible else 2*n)

def market_arrays(data):
    import numpy as np
    if 'paired_market' in data:
        p=data['paired_market'];n=p['pairs_per_zone'];price=np.array(p['energy_prices'],float);T=p['transfer_limit'];demand=np.asarray(p['demand'],float);pc=np.asarray(p['curtailment_price'],float)
    else:
        D=data;s=D['sets'];gen=s['G'];cons=s['C'];n=len(gen)//2;pr=[D['P_i'][D['bids_by_generator'][g][0]] for g in gen];price=np.array([pr[0],pr[n]],float);T=D['derived']['W']['upper'];demand=np.array([D['Q_c'][u] for u in cons]);pc=np.array([D['P_c'][u] for u in cons]);q=np.asarray([D['Q_i'][D['bids_by_generator'][g][0]] for g in gen]);ex=demand.copy();ex[0]+=T;ex[n]-=T
        if s['G_SLOW'] or s['G_FAST']!=gen or list(s['Z'])!=['z0','z1'] or s['R']!=['r0','r1'] or len(cons)!=2*n or not np.array_equal(q,ex) or not np.array_equal(pr,np.repeat(price,n)) or any(D['Q_g_R'][g]!=1 or D['Q_g_U'][g]!=q[i]+1 or D['generator_zone'][g]!=s['Z'][i//n] or D['generator_reserve_area'][g]!=s['R'][i//n] or D['consumer_zone'][cons[i]]!=s['Z'][i//n] for i,g in enumerate(gen)):raise ValueError('Changed two-zone market structure')
    if n<2 or price.shape!=(2,) or demand.shape!=(2*n,) or pc.shape!=demand.shape or not np.isfinite(np.r_[demand,pc,price,T]).all() or not (0<price[0]<price[1]<=min(pc) and min(demand)>T>0):raise ValueError('Invalid paired-market inputs')
    scheduled=demand.copy();scheduled[0]+=T;scheduled[n]-=T
    spec=data.get('paired_market',{});factor=float(spec.get('energy_offer_factor',1.));require=float(spec.get('area_reserve_requirement',n))
    if not 1<=factor<10 or not 0<require<=n:raise ValueError('Invalid bid quantity or zonal reserve requirement')
    q=scheduled*factor;pi=np.repeat(price,n);names=dict(v=2*n,w=2*n,x=2*n,y=2,p=2,varsigma=2*n,tau=2*n,nu=2*n,sigma_c=2*n,sigma_r=2,rho=2,pi=2,phi=1,gamma=2);ix={};i=0
    for k,count in names.items():ix[k]=np.arange(i,i+count,dtype=np.int32);i+=count
    return dict(n=n,demand=demand,pc=pc,q=q,price=price,T=T,pi=pi,ix=ix,C=i,offer_factor=factor,reserve_requirement=require,lower=float(scheduled@pi))

def market_start(b):
    import numpy as np
    v=np.zeros(b['C']);ix=b['ix'];v[ix['v']]=1/b['offer_factor'];v[ix['w']]=b['reserve_requirement']/b['n'];v[ix['p']]=[b['T'],-b['T']];v[ix['rho']]=b['price'];v[ix['phi']]=-b['price'][1];v[ix['gamma'][0]]=b['price'][1]-b['price'][0];return v

def market_read(b,sol):
    import numpy as np
    ix=b['ix'];dv=sol.get('decision_values',sol.get('all_variable_values',sol.get('variables')));a=np.zeros(b['C']);N=b['n']
    for key,indices in ix.items():
        if 'paired_market_decisions' in sol:
            q=sol['paired_market_decisions'][key];v=np.asarray(q if isinstance(q,list) else [q['constant']]*len(indices),float)
        elif key in dv and isinstance(dv[key],dict):
            if key in ('v','varsigma'):ks=[f'I_G{i//N}_{i%N}' for i in range(2*N)]
            elif key in ('w','tau','nu'):ks=[f'G{i//N}_{i%N}' for i in range(2*N)]
            elif key in ('x','sigma_c'):ks=[f'C{i//N}_{i%N}' for i in range(2*N)]
            elif key in ('y','sigma_r','pi'):ks=['r0','r1']
            elif key in ('p','rho'):ks=['z0','z1']
            elif key=='phi':ks=['scalar']
            else:ks=['upper','lower']
            v=np.asarray([dv[key][k] for k in ks],float)
        else:v=np.asarray([dv[f'{key}[{i}]'] for i in range(len(indices))],float)
        if v.shape!=indices.shape or not np.isfinite(v).all():raise ValueError('Invalid '+key+' vector');
        a[indices]=v
    return a

def market_check(data,sol):
    import numpy as np
    b=market_arrays(data);n=b['n']
    raw=sol.get('decision_values',sol.get('all_variable_values',sol.get('variables')))
    if isinstance(raw,dict) and 'paired_market_decisions' not in sol:
        # A complete zonal balance does not involve reserve prices or
        # shortages. A violated balance is conclusive even if those fields
        # were not exported. Never assume any value for the missing fields.
        names={f'{group}_{j}' for group,ids in b['ix'].items() if group!='phi' for j in range(len(ids))}|{'phi'}
        need={f'{key}_{j}' for key in ('v','x') for j in range(2*n)}|{'p_0','p_1'}
        if need<=raw.keys()<=names:
            if not all(type(raw[key]) in (float,int) and np.isfinite(raw[key]) for key in need):
                raise ValueError('Invalid submitted energy coordinates')
            def vector(key,count):return np.array([raw[f'{key}_{i}'] for i in range(count)],float)
            p=vector('p',2)
            net=(b['q']*vector('v',2*n)-b['demand']*(1-vector('x',2*n))).reshape(2,n).sum(1)
            residual=float(np.max(np.abs(p-net)))
            if np.isfinite(residual) and residual>1.e-5:
                return dict(passed=False,method='zonal_positions',partial_infeasibility=True,
                    supplied=p.tolist(),required=net.tolist(),minimum_violation=residual,constraint_tolerance=1.e-5)
            if raw.keys()==names:
                v={f'{key}[{j}]':raw[f'{key}_{j}'] for key,ids in b['ix'].items() if key!='phi' for j in range(len(ids))}
                v['phi[0]']=raw['phi']
                sol=dict(sol,decision_values=v)
    v=market_read(b,sol);V={k:v[i] for k,i in b['ix'].items()};q,c,pc,pr,T=b['q'],b['demand'],b['pc'],b['pi'],b['T'];zone=np.repeat([0,1],n);peak=0.;errors={}
    def test(k,z,eq=False):
        nonlocal peak
        e=float((np.abs(z) if eq else np.asarray(z)).max(initial=0.));peak=max(e,peak)
        if e>1e-5:errors[k]=e
    for k in ('v','w','x','y','varsigma','tau','nu','sigma_c','sigma_r','pi','gamma'):test(k+'_nonnegative',-V[k]);
    for k in ('v','w','x','y'):test(k+'_upper',V[k]-1)
    test('energy_surplus',q*(V['rho'][zone]-V['nu']-pr)-V['varsigma']);test('reserve_surplus',V['pi'][zone]-V['nu']-V['tau']);test('capacity',q*V['v']+V['w']-q-1);test('consumer_surplus',c*(V['rho'][zone]-pc)-V['sigma_c']);test('reserve_balance',b['reserve_requirement']*(1-V['y'])-V['w'].reshape(2,n).sum(1));test('reserve_response',b['reserve_requirement']*(V['pi']-20)-V['sigma_r']);net=(q*V['v']-c*(1-V['x'])).reshape(2,n).sum(1);test('zonal_positions',V['p']-net,True);test('zonal_price_support',V['rho']+V['phi'][0]+np.array([V['gamma'][0]-V['gamma'][1],0.]),True);test('balance',V['p'].sum(),True);test('facets',abs(V['p'][0])-T)
    obj=float((pr*q)@V['v']+(pc*c)@V['x']+20*b['reserve_requirement']*V['y'].sum());rent=-V['varsigma'].sum()-V['tau'].sum()+(q+1)@V['nu']+V['sigma_c'].sum()+V['sigma_r'].sum()+T*V['gamma'].sum();revenue=c.reshape(2,n).sum(1)@V['rho']+b['reserve_requirement']*V['pi'].sum();test('support',obj+rent-revenue);reported=float(sol.get('objective_value',sol.get('objective')))
    if not np.isfinite(reported):raise ValueError('Nonfinite reported market cost')
    test('objective',obj-reported,True);return dict(passed=peak<=1e-5,method='two_zone_source_primal_price_support_and_exact_transfer_facet_equations',variables=b['C'],constraints=8*n+12,max_violation=peak,violations=errors,objective_recomputed=obj)

def market_matrix(b):
    import numpy as np
    from scipy import sparse
    n=b['n'];N=2*n;ix=b['ix'];q,c,pc,pr,T=b['q'],b['demand'],b['pc'],b['pi'],b['T'];zone=np.repeat([0,1],n);j=np.arange(N);R=4*N+12;right=np.zeros(R);sense=np.full(R,b'<');rows=[];cols=[];coeff=[];cost=np.zeros(b['C']);cost[ix['v']]=pr*q;cost[ix['x']]=pc*c;cost[ix['y']]=20*b['reserve_requirement']
    def term(row,col,value):
        r,k,v=np.broadcast_arrays(row,col,value);rows.append(r.astype(np.int32,copy=False).ravel());cols.append(k.astype(np.int32,copy=False).ravel());coeff.append(v.astype(float,copy=False).ravel())
    term(j,ix['rho'][zone],q);term(j,ix['nu'],-q);term(j,ix['varsigma'],-1);right[j]=q*pr
    term(N+j,ix['pi'][zone],1);term(N+j,ix['nu'],-1);term(N+j,ix['tau'],-1);term(2*N+j,ix['v'],q);term(2*N+j,ix['w'],1);right[2*N+j]=q+1;term(3*N+j,ix['rho'][zone],c);term(3*N+j,ix['sigma_c'],-1);right[3*N+j]=c*pc
    pos=4*N;z=np.arange(2);term(pos+zone,ix['w'],-1);term(pos+z,ix['y'],-b['reserve_requirement']);right[pos:pos+2]=-b['reserve_requirement'];pos+=2;term(pos+z,ix['pi'],b['reserve_requirement']);term(pos+z,ix['sigma_r'],-1);right[pos:pos+2]=20*b['reserve_requirement'];pos+=2;term(pos+z,ix['p'],1);term(pos+zone,ix['v'],-q);term(pos+zone,ix['x'],-c);right[pos:pos+2]=-c.reshape(2,n).sum(1);sense[pos:pos+2]=b'=';pos+=2;term(pos+z,ix['rho'],1);term(pos+z,ix['phi'][0],1);term(pos,ix['gamma'],[1,-1]);sense[pos:pos+2]=b'=';pos+=2;term(pos,ix['p'],1);sense[pos]=b'=';pos+=1;term(pos+z,ix['p'][0],[1,-1]);right[pos:pos+2]=T;pos+=2
    for key,co in [('v',pr*q),('x',pc*c),('y',20*b['reserve_requirement']),('varsigma',-1),('tau',-1),('nu',q+1),('sigma_c',1),('sigma_r',1),('gamma',T),('rho',-c.reshape(2,n).sum(1)),('pi',-b['reserve_requirement'])]:term(pos,ix[key],co)
    assert pos+1==R;mat=sparse.coo_matrix((np.concatenate(coeff),(np.concatenate(rows),np.concatenate(cols))),shape=(R,b['C'])).tocsc();return mat,right,sense,cost

def solve_market(data,limit=3600):
    import os,time,numpy as np,gurobipy as gp
    begin=time.monotonic();deadline=min(begin+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=market_arrays(data);n,C,ix=b['n'],b['C'],b['ix'];A,r,s,c=market_matrix(b);R=len(r);lb=np.zeros(C);ub=np.full(C,gp.GRB.INFINITY);start=market_start(b)
    for k in ('p','rho','phi'):lb[ix[k]]=-gp.GRB.INFINITY
    for k in ('v','w','x','y'):ub[ix[k]]=1
    dual=np.zeros(R);dual[8*n+4:8*n+6]=-b['price'][1];dual[8*n+8]=b['price'][1];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=C,numconstrs=R,obj=c,lb=lb,ub=ub,sense=s,rhs=r,constr_csc=(A.data,A.indices,A.indptr)) as m:
            del A,r,s,lb,ub;m.Params.Method=0;m.Params.Presolve=0;m.Params.LPWarmStart=1;m.setAttr('PStart',start);m.setAttr('DStart',dual);m.Params.TimeLimit=max(0.,deadline-time.monotonic()-15);m.optimize()
            if not m.SolCount:raise ValueError(f'Market optimizer returned no solution, status {m.Status}')
            a=np.asarray(m.getAttr('X'));md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,iterations=m.IterCount,host_memory=mem,returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),remaining_gurobi_limit=m.Params.TimeLimit)
    digits={}
    for key,indices in ix.items():
        val=a[indices];digits[key]=dict(constant=float(val[0])) if np.all(val==val[0]) else val.tolist()
    objective=float(c@a);lower=b['lower'];sol=dict(status='optimal' if abs(objective-lower)<=1e-5 else 'feasible_not_proven_optimal',objective_value=objective,best_bound=lower,mip_gap=abs(objective-lower)/max(1.,abs(objective)),solver_metadata=md,paired_market_decisions=digits,optimality_certificate=dict(lower_bound=lower,method='Supply-bid ceilings total exactly the market demand. Zonal injections must balance, so each MWh saved by declining a bid requires one MWh of curtailment at a price at least as high as every bid, and all reserve shortage costs are nonnegative. The accepted full supply achieves its cost lower bound.'));
    if b['offer_factor']>1:
        sol['optimality_certificate']['method']='Use the energy price of each zone on its balance row. A curtailment costs at least the relevant energy price, a reserve shortage costs at least zero, and exporting at the full cheaper-to-dearer line limit minimizes aggregate cost. These three bounds are attained by the checked dispatch.'
    sol['validation']=market_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
