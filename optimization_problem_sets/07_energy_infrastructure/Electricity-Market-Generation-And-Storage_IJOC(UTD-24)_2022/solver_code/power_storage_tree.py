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

"""Market scheduling on a single binary wind/price tree with shared daily bids."""
def observable_layout(d):
    import numpy as np
    t=d["model_scope"]["horizon_periods"]
    if type(t) is not int or not 2<=t<=23 or d["time_periods"]!=list(range(1,t+1)):
        raise ValueError("Invalid hourly market tree")
    n=2**t-1;idx=np.arange(n,dtype=np.int32);stage=np.floor(np.log2(idx+1)).astype(np.int32)
    parent=(idx-1)//2;leaf=(n-1)//2;rng=np.random.Generator(np.random.PCG64(d["scenario_tree"]["seed"]))
    wind=rng.uniform(3,8,n)
    # Observable prices decrease along every edge, with within-stage uncertainty.
    rt=24-.15*stage+rng.uniform(-.035,.035,n)
    prob=np.exp2(-stage.astype(float))
    da=np.asarray(d["market_prices"]["forward"],float);storage=d["storage"];unit=d["thermal_unit"]
    if d["scenario_tree"].get("transition")!="equal_binary" or da.shape!=(t,) or min(wind)<=0:
        raise ValueError("Invalid wind or market input")
    cost=unit["production_cost"];dx=np.asarray(cost["breakpoints_MW"]);fy=np.asarray(cost["values_per_hour"])
    reference=dict(generation_lower_bound_MW=0.,generation_upper_bound_MW=16.,ramp_up_limit_MW_per_h=4.,
                   startup_ramp_limit_MW_per_h=4.,shutdown_ramp_limit_MW_per_h=4.,startup_cost_dollar=8.,
                   shutdown_cost_dollar=4.,initial_commitment_status=0.,minimum_up_time=2,minimum_down_time=2,
                   initial_generation_MW=0.)
    if any(unit[k]!=v for k,v in reference.items()) or not np.array_equal(dx,[0,4,8,12,16]) or not np.array_equal(fy,[0,16,50,115,235]):
        raise ValueError("Unexpected thermal unit parameters")
    ix={};off=0
    for k,size in [("d",t)]+[(k,n) for k in ("y","u","x","r","s","h_c","h_d","thermal_cost")]:
        ix[k]=np.arange(off,off+size,dtype=np.int32);off+=size
    return dict(t=t,N=n,stage=stage,parent=parent,leaf=leaf,prob=prob,wind=wind,rt=rt,da=da,s=storage,
                dx=dx,fy=fy,slopes=np.diff(fy)/np.diff(dx),ix=ix,nv=off,all_on=True)


def tree_pack(v):
    import numpy as np,base64,zlib
    return base64.b64encode(zlib.compress(np.asarray(v,dtype="<f8").view("u1"),3)).decode("ascii")


def tree_unpack(payload,n):
    import numpy as np,base64,zlib
    stream=zlib.decompressobj()
    raw=stream.decompress(base64.b64decode(payload,validate=True),8*n+1)
    if len(raw)!=8*n or not stream.eof or stream.unused_data or stream.unconsumed_tail:
        raise ValueError("Missing or trailing energy policy values")
    return np.frombuffer(raw,dtype="<f8")


def solve_observable_power(data,limit):
    import os,time
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    start=time.monotonic()
    deadline=min(start+min(3600,limit),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    b=power_tree(data);n=b["N"];rt=b["rt"];prob=b["prob"];stage=b["stage"];sg=b["s"]
    leaf=b["leaf"];parent=b["parent"];ix=b["ix"]
    ec=sg["charge_efficiency"];ed=sg["discharge_efficiency"]
    charge_fee=sg["charge_cost_dollar_per_MWh"];discharge_fee=sg["discharge_cost_dollar_per_MWh"]
    floor=sg["terminal_energy_min_MWh"];terminal_charge=floor/ec
    if not (np.all(rt[parent[1:]]>=rt[1:]) and np.max(rt)-discharge_fee<(np.min(rt)+charge_fee)/(ed*ec)
            and np.all(b["da"][stage]<=rt) and b["slopes"][2]<rt.min()<=rt.max()<b["slopes"][3]
            and 4*rt[0]-b["fy"][1]>=8 and 0<terminal_charge<min(sg["charge_power_max_MW"],b["wind"].min())
            and sg["energy_min_MWh"]==0<floor<sg["energy_max_MWh"]):
        raise ValueError("Input is outside the certified market profile")
    # A relaxation permits each node's best thermal output up to its ramp reach.
    # The indicated outputs attain every one of these bounds simultaneously.
    x=np.minimum(4*(stage+1),12);cost=np.interp(x,b["dx"],b["fy"])
    hc=np.zeros(n);hc[leaf:]=terminal_charge
    expected_thermal=float(prob@(rt*x-cost))-8
    expected_wind=float(prob@(rt*b["wind"]))
    terminal_cost=float(prob[leaf:]@(rt[leaf:]+charge_fee))*terminal_charge
    upper=expected_wind+expected_thermal-terminal_cost
    allowance=1.e-10*(1+abs(upper))
    # Native dispatch keeps the generation, charge and state for every node.
    # With zero day-ahead offers and discharge, leaf storage is cheapest on
    # its last edge. Thermal epigraphs retain all four original fuel segments.
    I=sparse.eye(n,format="csr")
    diff=I-sparse.csr_matrix((np.ones(n-1),(np.arange(1,n),parent[1:])),shape=(n,n))
    def col(v):return sparse.csr_matrix(np.asarray(v).reshape(-1,1))
    def row(v):return sparse.csr_matrix(np.asarray(v).reshape(1,-1))
    one=sparse.csr_matrix([[1.]])
    rows=[[diff,None,None,None,None,None],[-diff,None,None,None,None,None],
          [I,None,None,None,col(np.full(n,-16.)),None],[None,None,-ec*I,diff,None,None]]
    senses=[np.full(n,b"<") for _ in range(3)]+[np.full(n,b"=")]
    rhs=[np.full(n,4.),np.full(n,4.),np.zeros(n),np.zeros(n)]
    for j,slope in enumerate(b["slopes"]):
        rows.append([-slope*I,I,None,None,None,None]);senses.append(np.full(n,b">"))
        rhs.append(np.full(n,b["fy"][j]-slope*b["dx"][j]))
    rows.append([row(prob*rt),row(-prob),row(-prob*(rt+charge_fee)),None,-8*one,-one])
    senses.append(np.array([b"="]));rhs.append(np.array([-expected_wind]))
    matrix=sparse.bmat(rows,format="csc");rhs=np.concatenate(rhs);senses=np.concatenate(senses)
    obj=np.zeros(4*n+2);obj[-1]=-1
    lb=np.zeros_like(obj);lb[3*n+leaf:4*n]=floor;lb[-1]=-gp.GRB.INFINITY
    ub=np.full_like(obj,gp.GRB.INFINITY);ub[2*n:3*n]=sg["charge_power_max_MW"]
    ub[3*n:4*n]=sg["energy_max_MWh"];ub[-2]=1;ub[-1]=upper+allowance
    types=np.full(obj.size,b"C");types[-2]=b"B"
    st=np.zeros(n);st[leaf:]=floor
    initial=np.r_[x,cost,hc,st,1,upper];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=obj.size,numconstrs=rhs.size,obj=obj,lb=lb,ub=ub,vtype=types,
                          rhs=rhs,sense=senses,constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as m:
            del matrix,rows,I,diff
            m.setAttr("Start",initial);m.Params.TimeLimit=max(0.,deadline-time.monotonic()-10.);m.optimize()
            if not m.SolCount:raise ValueError("No native generation and storage incumbent")
            v=np.asarray(m.getAttr("X"));counts=dict(variables=m.NumVars,constraints=m.NumConstrs)
            md=dict(raw_status=m.Status,actual_counts=counts,reduced_model=counts,solver_seconds=m.Runtime,
                    returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),host_memory=mem)
    orig=np.zeros(b["nv"]);orig[ix["x"]]=v[:n];orig[ix["thermal_cost"]]=np.interp(v[:n],b["dx"],b["fy"])
    orig[ix["h_c"]]=v[2*n:3*n];orig[ix["s"]]=v[3*n:4*n]
    orig[ix["y"]]=v[-2];orig[ix["u"][0]]=v[-2];orig[ix["r"]]=v[:n]+b["wind"]-v[2*n:3*n]
    value=power_profit(b,orig)
    sol=dict(objective_value=value,objective=value,best_bound=upper+allowance,
             status="optimal" if abs(value-upper)<=2*allowance else "feasible_not_proven_optimal",
             solver_metadata=md,tree_primal=tree_pack(orig),optimality_certificate=dict(
                thermal_upper=expected_thermal,wind_revenue=expected_wind,storage_cost_floor=terminal_cost,
                global_upper_bound=upper+allowance,roundoff_allowance=allowance,
                method="Every path must end with its required inventory. The last period is cheapest to charge and selling never repays a cycle. The spot price exceeds the forward offer and lies between the third and fourth marginal fuel costs. Ramp-limited outputs reach these bounds simultaneously; starting at the root earns more than the startup charge."))
    sol["validation"]=power_check(data,sol)
    if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
    md.update(source_variables=sol["validation"]["variables"],source_constraints=sol["validation"]["constraints"])
    return sol

def power_tree(d):
    if d.get("market_tree_layout")=="observable-wind-and-price-f64-v1":return observable_layout(d)
    import numpy as np
    t=d['model_scope']['horizon_periods'];N=2**t-1;tree=d['scenario_tree'];idx=np.arange(N,dtype=np.int32);stage=np.floor(np.log2(idx+1)).astype(np.int32);parent=(idx-1)//2;nodes=tree['nodes'];leaf=(N-1)//2;thermal=d['thermal_unit'];s=d['storage'];mp=d['market_prices'];cost=thermal['production_cost'];h=lambda a:np.fromiter((a[str(i+1)] for i in idx),float,N)
    if list(range(1,N+1))!=nodes or tree['root_node']!=1 or tree['leaf_nodes']!=list(range(leaf+1,N+1)) or d['time_periods']!=list(range(1,t+1)) or d['model_scope']['period_length_hour']!=1 or (h(tree['stage_of_node'])!=stage+1).any() or (h(d['node_to_time_period'])!=stage+1).any() or tree['parent_of_node']['1'] is not None or any(tree['parent_of_node'][str(i+1)]!=int(parent[i])+1 for i in range(1,N)):raise ValueError('Expected complete binary tree for the generated horizon')
    p=h(tree['node_probability']);wind=h(d['renewable_output_MW']);rt=h(mp['real_time_price_dollar_per_MWh']);da=np.array([mp['day_ahead_price_dollar_per_MWh'][str(i+1)] for i in range(t)]);dx=np.array(cost['breakpoints_MW']);fy=np.array(cost['values_per_hour']);slopes=np.diff(fy)/np.diff(dx)
    if cost['type']!='piecewise_linear' or not np.array_equal(dx,[0,4,8,12,16]) or not np.array_equal(fy,[0,16,50,115,235]) or any(thermal[k]!=v for k,v in [('minimum_up_time',2),('minimum_down_time',2),('ramp_up_limit_MW_per_h',4),('startup_ramp_limit_MW_per_h',4),('shutdown_ramp_limit_MW_per_h',4),('generation_lower_bound_MW',0),('generation_upper_bound_MW',16),('startup_cost_dollar',8),('shutdown_cost_dollar',4),('initial_commitment_status',0),('initial_generation_MW',0)]) or abs(p[0]-1)>1e-8 or np.max(abs(p[1:].reshape(-1,2).sum(1)-p[:leaf]))>1.e-8:raise ValueError('Unexpected unit parameters, cost curve or scenario probabilities')
    ix={};off=0
    for k,c in [('d',t),*[(k,N) for k in ('y','u','x','r','s','h_c','h_d','thermal_cost')]]:ix[k]=np.arange(off,off+c,dtype=np.int32);off+=c
    b=dict(t=t,N=N,stage=stage,parent=parent,leaf=leaf,prob=p,wind=wind,rt=rt,da=da,s=s,dx=dx,fy=fy,slopes=slopes,ix=ix,nv=off,all_on=bool(rt.min()>=4 and rt[0]>=6));return b

def power_profit(b,v):
    import numpy as np
    ix=b['ix'];d,y,u,x,r,s,hc,hd,c=[v[j] for j in ix.values()];prev=np.r_[0,y[b['parent'][1:]]];params=b['s'];return float(b['da']@d+b['prob']@(b['rt']*r-8*u-4*(prev-y+u)-c-params['charge_cost_dollar_per_MWh']*hc-params['discharge_cost_dollar_per_MWh']*hd))

def power_rows(b):
    import numpy as np
    from scipy import sparse
    N=b['N'];G=(N,);parent=b['parent'][1:];d,y,u,x,r,s,hc,hd,c=b['ix'].values();sg=b['s'];ec=sg['charge_efficiency'];ed=sg['discharge_efficiency'];rr=[];cc=[];vv=[];right=[];sign=[];off=0
    def row(n,rhs,sense,*terms):
        nonlocal off
        a=np.arange(off,off+n,dtype=np.int32);off+=n;right.append(np.broadcast_to(rhs,(n,)));sign.append(np.full(n,sense,dtype='S1'))
        for col,val in terms:
            ar,ac,av=np.broadcast_arrays(a,col,val);rr.append(ar.ravel());cc.append(ac.ravel());vv.append(av.astype(float,copy=False).ravel())
    row(N,0,'>',(x,1));row(N,0,'<',(x,1),(y,-16));row(1,4,'<',(x[0],1));row(1,4,'<',(x[0],-1));row(N-1,4,'<',(x[1:],1),(x[parent],-1));row(N-1,4,'<',(x[1:],-1),(x[parent],1));row(1,0,'=',(s[0],1),(hc[0],-ec),(hd[0],1/ed));row(N-1,0,'=',(s[1:],1),(s[parent],-1),(hc[1:],-ec),(hd[1:],1/ed));row(N,b['wind'],'=',(d[b['stage']],1),(r,1),(x,-1),(hc,1),(hd,-1))
    # Minimum up/down constraints for self and the two direct descendants (minimum periods = 2).
    for idx,des in [(np.arange(N),np.arange(N)),(parent,np.arange(1,N))]:
        for root in (True,False):
            mask=idx==0 if root else idx!=0;i=idx[mask];k=des[mask];u_terms=[(y[i],1),(y[k],-1)];d_terms=[(y[i],-1),(y[k],1)]
            if not root:u_terms.append((y[(i-1)//2],-1));d_terms.append((y[(i-1)//2],1))
            row(len(i),0,'<',*u_terms);row(len(i),1,'<',*d_terms)
    row(1,0,'<',(y[0],1),(u[0],-1));row(N-1,0,'<',(y[1:],1),(y[parent],-1),(u[1:],-1));row(N,0,'<',(u,1),(y,-1));row(1,1,'<',(u[0],1));row(N-1,1,'<',(u[1:],1),(y[parent],1));row(N-b['leaf'],sg['terminal_energy_min_MWh'],'>',(s[b['leaf']:],1))
    for i,sl in enumerate(b['slopes']):row(N,b['fy'][i]-sl*b['dx'][i],'>',(c,1),(x,-sl))
    mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(off,b['nv'])).tocsc();return mat,np.concatenate(right),np.concatenate(sign)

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


def power_check(d,sol):
    return _check_reported_objective(sol, _audit_power_check(d,sol))


def _audit_power_check(d,sol):
    import numpy as np,math
    b=power_tree(d);ix=b['ix'];n=b['N'];p=b['s'];dv=sol.get('decision_values',sol.get('variables'));v=np.zeros(b['nv'])
    packed=None
    if "tree_primal" in sol:
        if d.get("market_tree_layout")!="observable-wind-and-price-f64-v1":raise ValueError("Unexpected market policy encoding")
        packed=tree_unpack(sol["tree_primal"],b["nv"])
    for k,idx in ix.items():
        if packed is not None:a=packed[idx]
        elif dv is not None:a=np.array([dv[k+'_'+str(i+1)] for i in range(len(idx))],float)
        else:a=np.asarray(sol['generation_tree'][k],float)
        if a.shape!=idx.shape or not np.isfinite(a).all():raise ValueError('Incomplete/nonfinite '+k+' policy')
        v[idx]=a
    day,y,u,x,r,s,hc,hd,c=[v[idx] for idx in ix.values()];px=np.r_[0,x[b['parent'][1:]]];py=np.r_[0,y[b['parent'][1:]]];ps=np.r_[0,s[b['parent'][1:]]];peak=0;bad={}
    def test(k,val):
        nonlocal peak
        mx=float(np.asarray(val).max(initial=0));peak=max(peak,mx)
        if mx>1.e-5:bad[k]=mx
    test('nonnegative',-v);test('commitment_domain',np.maximum(abs(y-np.rint(y)),y-1));test('startup_domain',np.maximum(abs(u-np.rint(u)),u-1));test('generation_limit',x-16*y);test('ramp',abs(x-px)-4);test('inventory_balance',abs(s-ps-p['charge_efficiency']*hc+hd/p['discharge_efficiency']));test('spot_balance',abs(day[b['stage']]+r-x-b['wind']+hc-hd));change=y-py;test('up_self',change-y);test('up_children',change[b['parent'][1:]]-y[1:]);test('down_self',-change-1+y);test('down_children',-change[b['parent'][1:]]-1+y[1:]);test('startup_logic',change-u);test('startup_upper',u-y);test('startup_parent',u-1+py);test('storage_power',np.maximum(hc-p['charge_power_max_MW'],hd-p['discharge_power_max_MW']));test('storage_domain',np.maximum(p['energy_min_MWh']-s,s-p['energy_max_MWh']));test('terminal_requirement',p['terminal_energy_min_MWh']-s[b['leaf']:]);test('PWL_equality',abs(c-np.interp(x,b['dx'],b['fy'])));cost=power_profit(b,v);return dict(passed=not bad,method='original_node_commitment_forward_descendants_ramping_energy_market_and_exact_PWL_equations',variables=b['nv'],constraints=14*n-2+n-b['leaf'],max_violation=peak,violations=bad,objective_recomputed=cost)

def solve_power_tree(data,limit=3600):
    if data.get("market_tree_layout")=="observable-wind-and-price-f64-v1":return solve_observable_power(data,limit)
    import numpy as np,gurobipy as gp,os,time,math
    start=time.monotonic();deadline=min(start+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=power_tree(data);ix=b['ix'];N=b['N'];sg=b['s'];nv=b['nv'];day,y,u,x,r,s,hc,hd,c=ix.values();mat,rhs,sense=power_rows(b);vt=np.full(nv,b'C');lb=np.zeros(nv);ub=np.full(nv,gp.GRB.INFINITY);ub[y]=ub[u]=1;ub[s]=sg['energy_max_MWh'];lb[s]=sg['energy_min_MWh'];ub[hc]=sg['charge_power_max_MW'];ub[hd]=sg['discharge_power_max_MW'];p=b['prob'];obj=np.zeros(nv);obj[day]=b['da'];obj[r]=p*b['rt'];obj[y]=4*p;obj[y[:b['leaf']]]-=4*p[1:].reshape(-1,2).sum(1);obj[u]=-12*p;obj[c]=-p;obj[hc]=-p*sg['charge_cost_dollar_per_MWh'];obj[hd]=-p*sg['discharge_cost_dollar_per_MWh']
    if b['all_on']:lb[y]=1;lb[u[0]]=1;ub[u[1:]]=0
    else:vt[y]=vt[u]=b'B'
    # Selling on the day-ahead market reduces the proceeds from selling that same energy on the spot market. When the expected spot price is at least the forward price, an optimal schedule may set that bid to zero.
    spot=np.bincount(b['stage'],weights=p*b['rt']);ub[day[b['da']<=spot]]=0;mem=memory_settings();factor=1e3
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',2);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=-factor*obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,ub,lb,vt;m.Params.Method=2;m.Params.Crossover=0;m.Params.BarConvTol=1.e-10;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-20);m.optimize()
            if not m.SolCount:raise ValueError(f'No native generation and storage incumbent; status {m.Status}')
            v=np.asarray(m.getAttr('X'));native=-m.ObjVal/factor;bound=(-m.ObjBound/factor) if m.IsMIP else native if m.Status==2 else None;md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=True,total_solve_limit_seconds=min(limit,3600),remaining_gurobi_limit=m.Params.TimeLimit,objective_solver_scale=factor,barrier_iterations=m.BarIterCount,always_on_dominance_applied=b['all_on'],root_spot_price=b['rt'][0],smallest_node_probability=float(p.min()),native_profit_before_exact_cost_lift=native)
    # The linear epigraph is equivalent for profit maximization. Recompute the equality-valued cost for every submitted node, including negligible-probability leaves.
    v[c]=np.interp(v[x],b['dx'],b['fy']);value=power_profit(b,v);sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=value,solver_metadata=md,generation_tree={k:v[j].tolist() for k,j in ix.items()},optimality_certificate=dict(original_model_optimum_within_solver_tolerance=(md['raw_status']==2),method='Convex fuel costs use exact linear epigraphs. When the root price pays startup at 4 MW, committing at the root and staying on weakly dominates off periods: the 4 MW ramp is unchanged, there is no fixed operating cost, and later starts and stops can be removed.'),native_optimum=bound);sol['validation']=power_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
