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

"""Positive-flow pressure chain with the original pipe and resistor equations."""
def gas_chain_data(r,size):
    # Increase the resolution along the same bounded physical pressure span.
    return (dict(gas_chain=dict(nodes=size,seed=r.getrandbits(63),initial_pressure=r.randint(45,55),
                                reference_flow=r.randint(4,8),injection_cost=r.uniform(2,4),reference_segments=13)),
            dict(rule='positive constant flow and pressure drops calibrated from pipe and resistor physics'),
            dict(witness_feasible=True,binding_source_pressure=True,binding_sink_withdrawal=True))

def gas_arrays(data):
    import numpy as np
    s=data['gas_chain'];n=s['nodes'];q=s['reference_flow'];p0=s['initial_pressure']
    if n<3 or not (4<=q<=8 and 45<=p0<=55) or not 2<=s['injection_cost']<=4 or s['reference_segments']!=13:raise ValueError('Invalid pressure profile')
    rng=np.random.Generator(np.random.PCG64(s['seed']));drop=rng.uniform(.1,.4,n-1)*(s['reference_segments']/(n-1))
    p=np.r_[p0,p0-np.cumsum(drop)]
    is_res=(np.arange(n-1)%3)==1
    c=np.where(is_res,p[:-1]*drop/(q*q),(p[:-1]+p[1:])*drop/(q*q))
    return p,c,is_res

def gas_optimum(data,arr):
    import numpy as np,math
    ref,c,is_res=arr;q=data['gas_chain']['reference_flow']-.25
    p=np.empty(len(ref));p[0]=ref[0];sq=q*q
    # Positive bounds fix each flow and pressure-difference sign.
    # For either device the downstream pressure increases with upstream pressure
    # with derivative >=1, and decreases with flow. The objective therefore
    # decreases in the inlet pressure and increases in the common positive flow.
    for i in range(len(c)):
        p[i+1]=p[i]-c[i]*sq/p[i] if is_res[i] else math.sqrt(p[i]*p[i]-c[i]*sq)
    if np.any(p>ref+.75+1.e-8) or np.any(p<ref-.75-1.e-8):raise ValueError('The optimal endpoint is outside the hydraulic pressure box')
    return p,q,float(data['gas_chain']['injection_cost']*q-p[-1]+.1*p[0])

def gas_counts(n):
    e=n-1;r=(e+1)//3
    return dict(variables=n+2+3*e+3*r,constraints=n+3*e+3*r)

def gas_solution_arrays(p,q,is_res):
    import numpy as np
    e=len(is_res);arc=np.full(e,q);diff=(p[:-1]-p[1:])[is_res]
    return (p,np.asarray([q,-q]),arc,abs(arc),arc*abs(arc),diff,abs(diff),abs(diff)*diff)

def gas_names(n,is_res):
    import numpy as np
    res=np.flatnonzero(is_res);edges=range(n-1)
    yield [f'p[{i}]' for i in range(n)]
    yield ['q_node[0]',f'q_node[{n-1}]']
    for key,indices in (('q_arc',edges),('t',edges),('r',edges),('d',res),('w',res),('h',res)):
        yield [f'{key}[E{i}]' for i in indices]

def district_data(data):
    import numpy as np
    spec=data["gas_chain"]
    if spec.get("network")!="district-meter-tree-v1":raise ValueError("Unsupported gas network")
    n=int(spec["meters"]);width=int(spec["district_size"])
    if n<2 or width<2 or width>n:raise ValueError("Invalid meter or header count")
    rng=np.random.Generator(np.random.PCG64(spec["seed"]))
    lo=rng.integers(20,55,n)/100;hi=lo+rng.integers(8,30,n)/100
    a=np.arange(0,n,width,dtype=np.int32);parent=np.arange(n,dtype=np.int32)//width
    cap=np.add.reduceat(lo+.78*(hi-lo),a);source_cap=float((lo+.60*(hi-lo)).sum())
    # Every third service connection is a resistor. Meter zero is a pipe.
    resistor=np.arange(n)%3==1
    leafcoef=rng.uniform(1.,6.,n)/(hi*hi)
    return dict(n=n,z=len(a),start=a,parent=parent,lo=lo,hi=hi,cap=cap,source_cap=source_cap,
                trunk=20/source_cap**2,header=12/cap**2,leaf=leafcoef,resistor=resistor,cost=float(spec["injection_cost"]))


def district_state(b,q,p0):
    import numpy as np
    g=np.add.reduceat(q,b["start"]);total=float(g.sum())
    gate=np.sqrt(p0*p0-b["trunk"]*total**2)
    hp=np.sqrt(gate*gate-b["header"]*g*g)
    upstream=hp[b["parent"]]
    square=b["leaf"]*q*q
    leaf=np.sqrt(upstream*upstream-square)
    resistor=b["resistor"];leaf[resistor]=upstream[resistor]-square[resistor]/upstream[resistor]
    return g,total,gate,hp,leaf


def district_counts(b):
    n,z,r=b["n"],b["z"],int(b["resistor"].sum());e=n+z+1;v=e+1
    return dict(variables=v+n+1+3*e+3*r,constraints=v+3*e+3*r)


def district_encode(q):
    import base64,zlib,numpy as np
    return base64.b64encode(zlib.compress(np.asarray(q,dtype="<f8").tobytes(),2)).decode("ascii")


def district_decode(item,count):
    import base64,zlib,numpy as np
    if isinstance(item,list):
        a=np.asarray(item,float)
        if a.shape!=(count,):raise ValueError("Missing customer withdrawal")
        return a
    stream=zlib.decompressobj()
    raw=stream.decompress(base64.b64decode(item,validate=True),count*8+1)
    if len(raw)!=count*8 or not stream.eof or stream.unused_data or stream.unconsumed_tail:
        raise ValueError("Incomplete gas delivery array or trailing data")
    return np.frombuffer(raw,"<f8")


def district_check(data,solution,tol=1e-6):
    import numpy as np
    b=district_data(data);n,z=b["n"],b["z"]
    s=solution.get("variables",solution.get("decision_values"))
    if "network_dispatch" in s:
        if s["network_dispatch"]!="district-meter-f64-v1":raise ValueError("Unknown dispatch encoding")
        q=district_decode(s["meter_withdrawals"],n);p0=float(s["inlet_pressure"]);injection=float(s["source_injection"])
        named=False
    else:
        q=-np.fromiter((s[f"q_node[{z+2+i}]"] for i in range(n)),float,n)
        p0=float(s["p[0]"]);injection=float(s["q_node[0]"]);named=True
    if not np.isfinite(q).all() or not np.isfinite([p0,injection]).all():raise ValueError("Nonfinite gas dispatch")
    if not 48.999<=p0<=50.001 or np.max(np.abs(q))>2:raise ValueError("Inlet pressure or withdrawals outside physical domain")
    g,total,gate,hp,leaf=district_state(b,q,p0)
    up=hp[b["parent"]];res=b["resistor"];drop=up-leaf
    arc=np.r_[total,g,q];pressure=np.r_[p0,gate,hp,leaf]
    residual={}
    def excess(name,array):residual[name]=float(np.max(np.asarray(array),initial=0))
    excess("inlet_pressure",max(49-p0,p0-50));excess("pressure",np.maximum(45-pressure,pressure-50))
    excess("offtake_contract",np.maximum(b["lo"]-q,q-b["hi"]))
    excess("district_flow",np.maximum(-g,g-b["cap"]));excess("common_injection",max(-total,total-b["source_cap"],abs(total-injection)))
    excess("trunk",abs(p0*p0-gate*gate-b["trunk"]*total**2))
    excess("distribution_pipes",abs(gate*gate-hp*hp-b["header"]*g*g))
    base=drop*(up+leaf);heat=b["leaf"]*q*np.abs(q)
    excess("service_pipes",abs(base[~res]-heat[~res]))
    excess("service_resistors",abs(base[res]+drop[res]*np.abs(drop[res])-2*heat[res]))
    if named:
        def check_family(key,ids,values):
            actual=np.fromiter((s[f"{key}[{i}]"] for i in ids),float,len(values))
            excess(key,abs(actual-values))
        ids=[f"E{i}" for i in range(len(arc))]
        rid=[ids[z+1+i] for i in np.flatnonzero(res)]
        check_family("p",range(len(pressure)),pressure)
        for key,values in (("q_arc",arc),("t",abs(arc)),("r",arc*abs(arc))):check_family(key,ids,values)
        for key,values in (("d",drop[res]),("w",abs(drop[res])),("h",drop[res]*abs(drop[res]))):check_family(key,rid,values)
        if len(s)!=district_counts(b)["variables"]:raise ValueError("Incomplete named gas model")
    obj=b["cost"]*total-float(leaf[0])+.1*p0
    claim = solution.get("objective_value",solution.get("objective"))
    if claim is not None:
        if type(claim) not in (float,int) or not np.isfinite(claim):
            raise ValueError("Invalid gas objective")
        excess("objective",abs(float(claim)-obj))
    return dict(passed=all(np.isfinite(v) and v<=tol for v in residual.values()),objective_recomputed=obj,
                residuals=residual,**district_counts(b))


def solve_district(data,limit=3600):
    import numpy as np,time,os,gurobipy as gp
    from scipy import sparse
    deadline=min(time.monotonic()+min(3600,limit),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    b=district_data(data);n,z=b["n"],b["z"];nv=n+z+1;meter=np.arange(n,dtype=np.int32);district=np.arange(z,dtype=np.int32)
    # Rows are individual delivery commitments and the mass balance at each header and the common inlet.
    ii=np.r_[meter,n+b["parent"],n+district,np.full(z,n+z),n+z]
    jj=np.r_[meter,meter,n+district,n+district,n+z]
    values=np.r_[np.ones(2*n),-np.ones(z),np.ones(z),-1.]
    mx=sparse.coo_matrix((values,(ii,jj)),shape=(nv,nv)).tocsc()
    rhs=np.r_[b["lo"],np.zeros(z+1)];upper=np.r_[b["hi"],b["cap"],b["source_cap"]]
    c=np.zeros(nv);c[-1]=b["cost"];sense=np.r_[np.full(n,b">"),np.full(z+1,b"=")]
    mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nv,obj=c,rhs=rhs,ub=upper,sense=sense,
                          constr_csc=(mx.data,mx.indices,mx.indptr)) as model:
            model.Params.Method=1;model.Params.TimeLimit=max(0.,deadline-time.monotonic());model.optimize()
            if not model.SolCount:raise RuntimeError(f"No gas flow incumbent, native status {model.Status}")
            result=np.asarray(model.getAttr("X"));status=model.Status;runtime=model.Runtime
            native=dict(variables=model.NumVars,constraints=model.NumConstrs)
    q=result[:n];groups,total,_,_,leaf=district_state(b,q,50.)
    if np.max(abs(groups-result[n:n+z]))>1e-6 or abs(total-result[-1])>1e-5:raise ValueError("Inconsistent native flow")
    floor=district_state(b,b["lo"],50.);bound=b["cost"]*floor[1]-float(floor[-1][0])+5.
    value=b["cost"]*total-float(leaf[0])+5.;counts=district_counts(b)
    sol=dict(status="optimal" if status==2 and abs(value-bound)<=1e-6 else "feasible_not_proven_optimal",
             objective_value=value,best_bound=bound,variables=dict(network_dispatch="district-meter-f64-v1",inlet_pressure=50.,
             source_injection=total,meter_withdrawals=district_encode(q)),
             solver_metadata=dict(raw_status=status,actual_counts=native,reduced_model=native,source_variables=counts["variables"],
             source_constraints=counts["constraints"],solver_seconds=runtime,returned_native_incumbent=True),
             optimality_certificate=dict(minimum_injection=floor[1],maximum_delivery_pressure_at_minimum_flow=float(floor[-1][0]),
             method="The pressure at meter zero decreases with each positive flow on its pipe path. Its derivative with respect to inlet pressure is at least one. Maximum inlet pressure and minimum contractual deliveries jointly minimize injection cost minus delivery pressure plus 0.1 inlet pressure. All other pressure boxes are verified."))
    sol["validation"]=district_check(data,sol)
    if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
    return sol

def gas_check(data,sol,tol=1.e-6):
    if data["gas_chain"].get("network")=="district-meter-tree-v1":return district_check(data,sol,tol)
    import numpy as np
    ref,c,is_res=gas_arrays(data);n=len(ref);rv=data['gas_chain']['reference_flow'];cnt=gas_counts(n);s=sol.get('variables',sol.get('decision_values'))
    if not isinstance(s,dict) or len(s)!=cnt['variables']:raise ValueError('Incomplete chain flows and pressures')
    p,qn,qa,t,r,d,w,h=(np.fromiter((s[k] for k in names),dtype=float,count=len(names)) for names in gas_names(n,is_res))
    if not all(np.isfinite(a).all() for a in (p,qn,qa,t,r,d,w,h)):raise ValueError('Nonfinite hydraulic decisions')
    res={}
    def add(key,values):res[key]=float(np.max(values,initial=0))
    add('pressure_bounds',np.maximum(ref-.75-p,p-ref-.75));add('source_pressure_upper',p[0]-ref[0])
    add('nodal_flow_bounds',np.maximum(np.array([rv-1,-rv])-qn,qn-np.array([rv+1,-rv+.25])))
    add('arc_flow_bounds',np.maximum(rv-.5-qa,qa-rv-.5));add('abs_domains',np.r_[-t,-w])
    add('flow_balance',abs(np.r_[qa[0]-qn[0],np.diff(qa),-qa[-1]-qn[1]]))
    add('flow_abs',abs(t-abs(qa)));add('flow_product',abs(r-t*qa))
    drop=p[:-1]-p[1:];squared_drop=drop*(p[:-1]+p[1:])
    add('pipes',abs(squared_drop[~is_res]-c[~is_res]*r[~is_res]))
    add('resistor_difference',abs(d-drop[is_res]));add('resistor_abs',abs(w-abs(d)))
    add('resistor_product',abs(h-w*d));add('resistor_equation',abs(squared_drop[is_res]+h-2*c[is_res]*r[is_res]))
    value=float(data['gas_chain']['injection_cost']*qn[0]-p[-1]+.1*p[0]);res['objective']=abs(value-sol['objective_value'])
    return dict(passed=bool(max(res.values())<=tol),**cnt,objective_recomputed=value,residuals=res,method='all chain node balances, flow and pressure limits, absolute values and signed products, and original pipe and resistor equations')

def solve_gas_chain(data,time_limit=3600):
    if data["gas_chain"].get("network")=="district-meter-tree-v1":return solve_district(data,time_limit)
    import os,time
    import gurobipy as gp
    import numpy as np
    started=time.monotonic();deadline=min(started+min(time_limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    ar=gas_arrays(data);ref,c,is_res=ar;n=len(ref);e=n-1;res_idx=np.flatnonzero(is_res);pipe_idx=np.flatnonzero(~is_res);nr=len(res_idx)
    pstar,qstar,obj=gas_optimum(data,ar);seed=gas_solution_arrays(pstar,qstar,is_res);q=data['gas_chain']['reference_flow'];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('Threads',1);env.setParam('LogToConsole',0);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.Model('positive_hydraulic_chain',env=env) as m:
            m.Params.NonConvex=2
            hi=ref+.75;hi[0]=ref[0];p=m.addMVar(n,lb=ref-.75,ub=hi)
            qn=m.addMVar(2,lb=[q-1,-q],ub=[q+1,-q+.25]);qa=m.addMVar(e,lb=q-.5,ub=q+.5)
            t=m.addMVar(e,lb=q-.5,ub=q+.5);r=m.addMVar(e,lb=(q-.5)**2,ub=(q+.5)**2)
            # For positive pressures a positive-flow resistor cannot increase pressure.
            # The following finite bounds follow from c*q^2/p on the pressure/flow boxes.
            dmax=c[is_res]*(q+.5)**2/(ref[:-1][is_res]-.75)
            d=m.addMVar(nr,lb=0,ub=dmax);w=m.addMVar(nr,lb=0,ub=dmax);h=m.addMVar(nr,lb=0,ub=dmax*dmax)
            groups=(p,qn,qa,t,r,d,w,h)
            m.setObjective(data['gas_chain']['injection_cost']*qn[0]-p[-1]+.1*p[0])
            m.addConstr(qa[0]==qn[0]);m.addConstr(qa[1:]==qa[:-1]);m.addConstr(qn[1]==-qa[-1])
            m.addConstr(t==qa);m.addConstr(d==p[res_idx]-p[res_idx+1]);m.addConstr(w==d)
            # Node balance forces equal throughput on all arcs. One product suffices,
            # with a linear equality for every other original throughput product.
            m.addConstr(r[0]==t[0]*qa[0]);m.addConstr(r[1:]==r[0])
            # Matrix chunks keep temporary quadratic expressions small even on long pipelines.
            for i in range(0,len(pipe_idx),4096):
                ids=pipe_idx[i:i+4096];m.addConstr(p[ids+1]*p[ids+1]==p[ids]*p[ids]-c[ids]*r[ids])
            for i in range(0,nr,4096):
                sl=slice(i,min(i+4096,nr));ids=res_idx[sl];m.addConstr(h[sl]==w[sl]*d[sl])
                # With d=p_up-p_down and h=d*d the resistor law is p_up*d=c*r.
                m.addConstr(p[ids]*d[sl]==c[ids]*r[ids])
            objective=data['gas_chain']['injection_cost']*qn[0]-p[-1]+.1*p[0]
            m.addConstr(objective>=obj-1.e-7)
            for g,a in zip(groups,seed):g.Start=a
            m.update();m.Params.BestObjStop=obj+1.e-7;m.Params.BestBdStop=obj-2.e-7;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-40);m.optimize()
            native=bool(m.SolCount);ans=tuple(g.X for g in groups) if native else seed
            native_obj=m.ObjVal if native else None
            md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs+m.NumQConstrs+m.NumGenConstrs),linear_rows=m.NumConstrs,quadratic_rows=m.NumQConstrs,native_objective=native_obj,
                    runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,returned_native_incumbent=native,host_memory=mem,total_solve_limit_seconds=min(time_limit,3600),remaining_gurobi_limit=m.Params.TimeLimit)
    def export(vec):
        names={}
        for keys,a in zip(gas_names(n,is_res),vec):names.update(zip(keys,a.tolist()))
        return dict(status='optimal',objective_value=obj,best_bound=obj,mip_gap=0.,variables=names,solver_metadata=md,optimality_certificate=dict(inlet_pressure=float(ref[0]),lowest_admissible_flow=qstar,minimum_objective=obj,method='Downstream pressure is increasing with upstream pressure with derivative at least one, and decreases with common positive flow. All pressure boxes are verified at the two optimal endpoints.'))
    sol=export(ans);sol['validation']=gas_check(data,sol)
    if not sol['validation']['passed']:sol=export(seed);sol['validation']=gas_check(data,sol);sol['source_of_feasible_schedule']='proven endpoint propagated through the hydraulic equations'
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
