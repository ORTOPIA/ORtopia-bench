"""Connected AC ring with independently operated shunts under distinct circuit outages."""
import math
import time
import numpy as np


def flow(data,v,theta):
    line=data['circuits'];o=np.asarray(line['origin']);d=np.asarray(line['destination']);g=np.asarray(line['conductance']);b=np.asarray(line['susceptance']);ch=np.asarray(line['charging'])
    vo=v[o];vd=v[d];angle=theta[o]-theta[d];cc=vo*vd*np.cos(angle);ss=vo*vd*np.sin(angle)
    return np.column_stack((g*vo*vo-g*cc-b*ss,-(b+ch/2)*vo*vo+b*cc-g*ss,
                            g*vd*vd-g*cc+b*ss,-(b+ch/2)*vd*vd+b*cc+g*ss))


def injection(data,flows):
    n=data['buses'];origin=np.asarray(data['circuits']['origin']);dest=np.asarray(data['circuits']['destination'])
    p=np.bincount(origin,weights=flows[:,0],minlength=n)+np.bincount(dest,weights=flows[:,2],minlength=n)
    q=np.bincount(origin,weights=flows[:,1],minlength=n)+np.bincount(dest,weights=flows[:,3],minlength=n)
    return p+data['active_load'],q+data['reactive_load']


def dispatch_reference(data):
    n=data['buses'];v=np.asarray(data['voltage_limits'])[:,:2].mean(1)
    flows=flow(data,v,np.zeros(n));p,q=injection(data,flows);out=np.asarray(data['outaged_circuits']);line=data['circuits'];o=np.asarray(line['origin'])[out];d=np.asarray(line['destination'])[out]
    if np.max(abs(flows[out][:,[0,2]]))>1e-12:raise ValueError('The parallel charging circuits require zero active loss under the reference state')
    rhs=np.broadcast_to(q,(len(out)+1,n)).copy();rows=np.arange(1,len(out)+1)
    rhs[rows,o]-=flows[out,1];rhs[rows,d]-=flows[out,3]
    return v,flows,p,rhs


def generate(n,seed):
    if n<8 or n%2:raise ValueError('Choose an even number of at least eight bus/generator intersections')
    rng=np.random.default_rng(seed);idx=np.arange(n);lo=rng.uniform(.977,.985);hi=rng.uniform(1.014,1.022)
    voltage=np.where(idx%2,lo,hi);origin=np.r_[idx,idx];dest=np.r_[(idx+1)%n,(idx+2)%n];m=len(origin)
    # The backbone and bypass circuits have nonzero resistance and admittance.
    # Each bypass connects equal nominal voltage zones and has positive line
    # charging. Removing it changes the required reactive support at both ends.
    line=dict(origin=origin.tolist(),destination=dest.tolist(),conductance=rng.uniform(.005,.009,m).tolist(),
        susceptance=(-rng.uniform(.8,1.4,m)).tolist(),charging=rng.uniform(.075,.115,m).tolist())
    demand=rng.uniform(.0015,.0025,n);reactive=rng.uniform(.017,.031,n);out=(n+rng.permutation(n)).tolist()
    d=dict(polar_grid_encoding='single_circuit_reactive_corridor_v1',buses=n,circuits=line,outaged_circuits=out,reference_bus=0,
           voltage_limits=np.column_stack((voltage-.012,voltage+.012,voltage-.022,voltage+.022)).tolist(),
           active_load=demand.tolist(),reactive_load=reactive.tolist(),droop=rng.uniform(.6,1.3,n).tolist(),
           active_cost=np.column_stack((rng.uniform(.001,.003,n),rng.uniform(.15,.4,n))).tolist(),
           mismatch_cost=np.column_stack((rng.uniform(65,100,n),rng.uniform(45,90,n))).tolist(),
           overload_price=rng.uniform(15,45,m).tolist(),
           metadata={'instance_id':f'polar-city-{seed}','seed':seed,'model':'Preventive SC-AC-OPF, corrected source formulation (24), polar B',
                     'scope':'One connected AC backbone and parallel reinforcement corridors. Every listed contingency is a different physical circuit outage; the same preventive dispatch and voltage references apply throughout.'})
    actual,flows,target,rhs=dispatch_reference(d);assert np.all(target>0)
    rng_margin=rng.uniform(.007,.013,n);base_shunt=(rhs[0]*rng.uniform(.45,.7,n))/actual**2
    adjustment=(rhs-rhs[0])/actual**2
    bcontrol=base_shunt+.45*adjustment;qcontrol=rhs-bcontrol*actual**2
    d['shunt_limits']=np.column_stack((bcontrol.min(0)-rng_margin,bcontrol.max(0)+rng_margin)).tolist()
    d['generator_limits']=np.column_stack((np.zeros(n),target/rng.uniform(.78,.92,n),qcontrol.min(0)-rng_margin*actual**2,qcontrol.max(0)+rng_margin*actual**2)).tolist()
    current=np.maximum(np.hypot(flows[:,0],flows[:,1])/actual[origin],np.hypot(flows[:,2],flows[:,3])/actual[dest])
    d['normal_rating']=(current/rng.uniform(.82,.95,m)).tolist()
    d['emergency_rating']=(np.maximum(d['normal_rating'],current/rng.uniform(.82,.95,m))).tolist()
    impacts=np.maximum(np.hypot(flows[out,0],flows[out,1]),np.hypot(flows[out,2],flows[out,3]))
    if impacts.min()<=.01*demand.sum() or np.count_nonzero(current>.005*demand.sum())<m/2 or np.ptp(actual)<.008:
        raise ValueError('Frozen circuit contingencies fail the source nontrivial-flow/effectiveness test')
    return d


def dims(d):
    n=d['buses'];E=len(d['circuits']['origin']);K=len(d['outaged_circuits'])
    # Original variable families v, theta, b, two signed bus imbalances, p, q,
    # all four terminal flows (including outage flow zeros), scalar frequency,
    # and online generator/bus response plus the two endpoint overloads.
    return dict(variables=(5*n+2*n+4*E)*(K+1)+K+2*(2*n*K+(K+1)*E-K),
                constraints_lower_bound=(K+1)*(3*n+4*E)+K*2*n)


def profiles(obj,n,k):
    if isinstance(obj,dict):
        b=np.asarray(obj['default'],dtype=float)
        if b.shape!=(n,) or not np.isfinite(b).all():raise ValueError('Malformed shared condition row')
        z=np.broadcast_to(b,(k,n)).copy();seen=set()
        for case,bus,value in obj['changes']:
            if any(type(i) not in (int,float) or not math.isfinite(i) or i!=int(i) for i in (case,bus)):raise ValueError('Invalid condition coordinate')
            case,bus=map(int,(case,bus))
            if not (0<=case<k and 0<=bus<n) or (case,bus) in seen:raise ValueError('Duplicate or out-of-range condition change')
            seen.add((case,bus));z[case,bus]=value
    else:z=np.asarray(obj,dtype=float)
    if z.shape!=(k,n) or not np.isfinite(z).all():raise ValueError('Wrong condition dimensions or nonfinite controls')
    return z


def replay(d,sol,states=False):
    try:
        z=sol['decision_values']
        if z['encoding']!='condition_polar_controls_v1':raise ValueError('Unknown polar control schema')
        n=d['buses'];out=d['outaged_circuits'];K=len(out);m=len(d['circuits']['origin']);o=np.asarray(d['circuits']['origin']);end=np.asarray(d['circuits']['destination'])
        gen=np.asarray(d['generator_limits']);bv=np.asarray(d['shunt_limits']);vv=np.asarray(d['voltage_limits']);droop=np.asarray(d['droop'])
        p,q,b,v,t=(profiles(z[k],n,K+1) for k in ('active','reactive','shunt','voltage','angle'));delta=np.asarray(z['frequency'],dtype=float)
        if delta.shape!=(K,) or not np.isfinite(delta).all():raise ValueError('Invalid contingency frequencies')
        penalty=np.asarray(d['mismatch_cost']);pg=np.asarray(d['active_cost']);price=np.asarray(d['overload_price'])
        obj=float(np.sum(pg[:,0]*p[0]+pg[:,1]*p[0]**2));worst=0.;active_error=reactive_error=0.;extra={}
        for row in z.get('additional_overload',[]):
            if len(row)!=4:raise ValueError('Expected a condition, line and two nonnegative terminal overload increments')
            j,e,u,w=row
            if type(j) not in (int,float) or type(e) not in (int,float) or int(j)!=j or int(e)!=e or not 0<=j<=K or not 0<=e<m or (j and out[int(j)-1]==e) or min(u,w)<0 or not math.isfinite(u+w) or (j,e) in extra:raise ValueError('Invalid optional overload')
            extra[int(j),int(e)]=(u,w)
        raw=[];ratings=np.asarray([d['normal_rating'],d['emergency_rating']]);zero=np.zeros(m)
        for j in range(K+1):
            vg=v[j];theta=t[j];active=p[j];reactive=q[j];shunt=b[j];limits=vv[:,:2] if j==0 else vv[:,2:]
            worst=max(worst,float(np.max(np.maximum.reduce((limits[:,0]-vg,vg-limits[:,1],gen[:,0]-active,active-gen[:,1],gen[:,2]-reactive,reactive-gen[:,3],bv[:,0]-shunt,shunt-bv[:,1])))),abs(theta[d['reference_bus']]))
            R=flow(d,vg,theta)
            if j:R[out[j-1]]=0
            physicalP,physicalQ=injection(d,R);sp=active-physicalP;sq=reactive+shunt*vg*vg-physicalQ
            active_error=max(active_error,float(np.max(abs(sp))));reactive_error=max(reactive_error,float(np.max(abs(sq))))
            if j:
                dv=vg-v[0];dp=active-(p[0]+droop*delta[j-1])
                worst=max(worst,float(np.max(np.maximum.reduce((np.maximum(dv,0)*(reactive-gen[:,2]),np.maximum(-dv,0)*(gen[:,3]-reactive),
                              np.maximum(dp,0)*(active-gen[:,0]),np.maximum(-dp,0)*(gen[:,1]-active))))))
            rating=ratings[int(j>0)]
            u=np.maximum(0,np.hypot(R[:,0],R[:,1])-rating*vg[o]);w=np.maximum(0,np.hypot(R[:,2],R[:,3])-rating*vg[end])
            for (event,e),add in extra.items():
                if j==event:u[e]+=add[0];w[e]+=add[1]
            obj+=float(np.sum(penalty[:,0]*sp*sp+penalty[:,1]*sq*sq)+price@(u+w))/(K if j else 1.)
            if states:raw.append((R,sp,sq,u,w))
        if 'objective_value' in sol:
            claimed=float(sol['objective_value'])
            if not math.isfinite(claimed) or abs(claimed-obj)>1e-7+1e-9*abs(obj):raise ValueError('Incorrect mean-contingency polar objective')
        report=dict(passed=worst<=1e-7,maximum_control_or_complementarity_residual=float(worst),objective_recomputed=obj,
                    maximum_active_mismatch=active_error,maximum_reactive_mismatch=reactive_error,physical_conditions=K+1,source_model=dims(d))
        if states:return report,raw
        return report
    except (ValueError,KeyError,IndexError,TypeError,OverflowError) as ex:return dict(passed=False,violation=str(ex))


def sparse_profile(values):
    changes=[]
    for j in range(1,len(values)):
        for i in np.flatnonzero(values[j]!=values[0]):changes.append([j,int(i),float(values[j,i])])
    return dict(default=values[0].tolist(),changes=changes)


def solve(d,budget):
    import gurobipy as gp
    started=time.monotonic();v,R,p0,rhs=dispatch_reference(d);n=d['buses'];K=len(d['outaged_circuits']);L=np.asarray(d['generator_limits']);B=np.asarray(d['shunt_limits'])
    # Every coordinate has a positive no-mismatch range: the local online unit
    # may change its reactive output in the opposite direction at the same
    # voltage set point. Reference voltages and physical line flows are unchanged.
    lower=np.maximum(B[:,0],(rhs-L[:,3])/v**2);upper=np.minimum(B[:,1],(rhs-L[:,2])/v**2)
    width=float(np.min(upper-lower))
    if width<=1e-8:raise ValueError('A contingency has no strictly variable zero-imbalance shunt setting')
    bmid=(upper+lower)/2;qs=rhs-bmid*v**2
    ca=np.asarray(d['active_cost']);pen=np.asarray(d['mismatch_cost'])[:,0]
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        with gp.Model('preventive_polar_dispatch_and_reactive_controls',env=env) as m:
            m.Params.Threads=2;m.Params.TimeLimit=max(.01,budget-(time.monotonic()-started)-5)
            p=m.addMVar(n,lb=L[:,0],ub=L[:,1],name='preventive_active_generation')
            imbalance=m.addMVar(n,lb=-gp.GRB.INFINITY,name='common_active_mismatch')
            b=m.addMVar((K+1,n),lb=np.broadcast_to(B[:,0],rhs.shape),ub=np.broadcast_to(B[:,1],rhs.shape),name='condition_shunt')
            q=m.addMVar((K+1,n),lb=np.broadcast_to(L[:,2],rhs.shape),ub=np.broadcast_to(L[:,3],rhs.shape),name='condition_reactive_generation')
            m.addConstr(q+b*(v*v)==rhs);m.addConstr(imbalance==p-p0)
            m.setObjective(ca[:,0]@p+(p*ca[:,1])@p+(imbalance*(2*pen))@imbalance)
            m.optimize()
            if not m.SolCount:raise ValueError('No native polar-reactive incumbent')
            active=p.X;obj=m.ObjVal;status=m.Status;sec=m.Runtime;native=dict(variables=m.NumVars,constraints=m.NumConstrs)
    broadcast=lambda a:dict(default=a.tolist(),changes=[])
    z=dict(encoding='condition_polar_controls_v1',active=broadcast(active),reactive=sparse_profile(qs),shunt=bmid.tolist(),
           voltage=broadcast(v),angle=broadcast(np.zeros(n)),frequency=[0.]*K,additional_overload=[])
    verification=replay(d,dict(decision_values=z))
    if not verification['passed'] or abs(obj-verification['objective_recomputed'])>1e-7+1e-8*abs(obj):raise ValueError(('Polar objective mismatch',obj,verification))
    obj=verification['objective_recomputed']
    return dict(status='feasible_not_proven_optimal',objective_value=obj,best_bound=0.,certified_relative_gap=0. if obj==0 else 1.,native_status=status,native_seconds=sec,
                validation=verification,decision_values=z,solver_metadata=dict(actual_counts=native,source_model=dims(d),minimum_zero_imbalance_shunt_width=width,
                conditional_objective=obj,native_scope='The full stated Gurobi subproblem optimizes base active dispatch and all reactive/shunt coordinates at a checked set of polar voltages and zero common frequency change. Independent AC replay reconstructs every line and both signed bus mismatches. Zero is a valid lower bound for the unrestricted nonnegative-cost formulation.'))
def original_input(d,contract_sha256):
    """Materialize the source verifier's bus/branch schema for independent replay."""
    n=d['buses'];m=len(d['circuits']['origin']);out=d['outaged_circuits']
    N=[f'n{i:04d}' for i in range(n)];G=[f'g{i:04d}' for i in range(n)];E=[f'e{i:04d}' for i in range(m)];K=[f'k{i+1:04d}' for i in range(len(out))];T=['0']+K
    def cost(lin,quad):
        var={'op':'var','name':'x'}
        return {'definition':f'{lin}*x+{quad}*x^2','domain':'real','encoding':{'format':'exact_expression_tree_v1','root':{'op':'add','args':[{'op':'mul','args':[lin,var]},{'op':'mul','args':[quad,{'op':'pow','base':var,'exponent':2}]}]}}}
    def indexed(keys,rows,fields):return {id:dict(zip(fields,row)) for id,row in zip(keys,rows)}
    arr=d['circuits'];o=dict(zip(E,[N[i] for i in arr['origin']]));e=dict(zip(E,[N[i] for i in arr['destination']]))
    return dict(sets=dict(N=N,G=G,E=E,K=K),derived=dict(K0=T,contingency_count=len(K),terminal_voltage={name:{k:{t:f'v[{b},{t}]' for t in T} for k,b in src.items()} for name,src in [('origin',o),('destination',e)]}),
        online={'generators':{t:list(G) for t in T},'lines':{t:[q for j,q in enumerate(E) if t=='0' or j!=out[h-1]] for h,t in enumerate(T)}},
        connections=dict(generator_bus=dict(zip(G,N)),line_origin=o,line_destination=e),reference_bus=N[d['reference_bus']],
        loads=indexed(N,zip(d['active_load'],d['reactive_load']),('active','reactive')),droop=dict(zip(G,d['droop'])),
        line_admittance=indexed(E,zip(arr['conductance'],arr['susceptance'],arr['charging']),('conductance','susceptance','charging_susceptance')),
        limits=dict(voltage=indexed(N,d['voltage_limits'],('lower','upper','emergency_lower','emergency_upper')),
                    generation=indexed(G,d['generator_limits'],('active_lower','active_upper','reactive_lower','reactive_upper')),
                    shunt=indexed(N,d['shunt_limits'],('lower','upper')),line_rating=indexed(E,zip(d['normal_rating'],d['emergency_rating']),('normal','emergency'))),
        costs=dict(generation={g:cost(*cc) for g,cc in zip(G,d['active_cost'])},overload={e:cost(cc,0) for e,cc in zip(E,d['overload_price'])},
                   imbalance={n:{'active':cost(0,a),'reactive':cost(0,b)} for n,(a,b) in zip(N,d['mismatch_cost'])}),
        metadata=dict(d['metadata'],model_contract_sha256=contract_sha256,scenario_outages={k:{'type':'line','equipment':E[e]} for k,e in zip(K,out)}))


def original_states(d,sol,raw):
    """Expand submitted physical set points into all original flows, slacks and controllers."""
    check,physical=replay(d,sol,states=True);K=len(d['outaged_circuits']);n=d['buses'];z=sol['decision_values'];T=raw['derived']['K0'];s=raw['sets'];N,G,E=s['N'],s['G'],s['E'];W={}
    p,q,b,v,angle=(profiles(z[key],n,K+1) for key in ('active','reactive','shunt','voltage','angle'))
    for j,t in enumerate(T):
        R,sp,sq,oh,dh=physical[j];W[t]=dict(v=dict(zip(N,v[j].tolist())),theta=dict(zip(N,angle[j].tolist())),p=dict(zip(G,p[j].tolist())),q=dict(zip(G,q[j].tolist())),
            b=dict(zip(N,b[j].tolist())),flow=dict(zip(E,R.tolist())),sigma_P=dict(zip(N,sp.tolist())),sigma_Q=dict(zip(N,sq.tolist())),overload=dict(zip(E,np.column_stack((oh,dh)).tolist())))
        if j:
            freq=z['frequency'][j-1];dv=v[j]-v[0];dp=p[j]-(p[0]+np.asarray(d['droop'])*freq)
            W[t].update(delta=freq,nu_plus=dict(zip(N,np.maximum(dv,0).tolist())),nu_minus=dict(zip(N,np.maximum(-dv,0).tolist())),
                rho_plus=dict(zip(G,np.maximum(dp,0).tolist())),rho_minus=dict(zip(G,np.maximum(-dp,0).tolist())))
    return W
