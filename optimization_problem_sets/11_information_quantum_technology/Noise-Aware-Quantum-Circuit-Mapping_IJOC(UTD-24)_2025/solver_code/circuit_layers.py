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

"""Full token-allocation MILP and a fixed-hardware dynamic programming certificate."""
def circuit_parts(data):
    import numpy as np
    from collections import deque
    q=data['sets']['Q'];sites=data['sets']['V'];Q,V=len(q),len(sites);T=len(data['layers']);lam=float(data['lambda_weight']);qi={v:i for i,v in enumerate(q)};vi={v:i for i,v in enumerate(sites)}
    if Q!=4 or V!=5 or T<1 or not 0<=lam<=1 or data.get('initial_mapping'):raise ValueError('Invalid compact circuit dimensions or initial state')
    arcs=sorted({(vi[a],vi[b]) for edge in data['hardware_edges'] for a,b in (edge,edge[::-1])});neigh=[{j for i,j in arcs if i==k} for k in range(V)];dist=np.full((V,V),np.inf)
    for i in range(V):
        dist[i,i]=0;todo=deque([i]);
        while todo:
            a=todo.popleft()
            for b in neigh[a]:
                if np.isinf(dist[i,b]):dist[i,b]=dist[i,a]+1;todo.append(b)
    if not np.isfinite(dist).all():raise ValueError('Disconnected hardware graph')
    sg=np.array([data['single_qubit_costs'][i] for i in sites]);tw=np.array([data['two_qubit_costs'][sites[i]][sites[j]] for i,j in arcs]);spec=[(h,k) for h,(i,j) in enumerate(arcs) for k in sorted((neigh[i]|neigh[j])-{i,j})];ct=np.array([max(0.,(data['error_rate_ratios'][sites[arcs[h][0]]][sites[arcs[h][1]]][sites[k]]-1)*sg[k]) for h,k in spec]);layers=[tuple((qi[p],qi[r]) for p,r in lay) for lay in data['layers']];
    if any(len({x for pair in lay for x in pair})!=2*len(lay) or not lay for lay in layers):raise ValueError('Incompatible gates in one layer')
    gate=np.array([pair for lay in layers for pair in lay],dtype=np.int32);gt=np.repeat(np.arange(T),[len(lay) for lay in layers]);return dict(Q=Q,V=V,T=T,q=q,sites=sites,arcs=np.asarray(arcs,dtype=np.int32),spec=np.asarray(spec,dtype=np.int32),dist=dist,sg=sg,tw=tw,ct=ct,layers=layers,gate=gate,gt=gt,lam=lam)

def circuit_path(p):
    import numpy as np,itertools
    Q,V,T=p['Q'],p['V'],p['T'];states=np.array(list(itertools.permutations(range(V),Q)),dtype=np.int32);state=np.any(states[:,:,None]==np.arange(V),axis=1);same=(state[:,None,:]==state[None,:,:]).all(axis=2);D=p['dist'][states[:,None,:],states[None,:,:]].sum(axis=2);travel=(1-p['lam'])*D;travel[~same]=np.inf
    lookup=np.full((V,V),-1,dtype=np.int32);lookup[tuple(p['arcs'].T)]=np.arange(len(p['arcs']));cost_by_arc=np.zeros((len(p['arcs']),V));cost_by_arc[tuple(p['spec'].T)]=p['ct'];cache={};history=np.empty((T,len(states)),dtype=np.uint8);ids=np.arange(len(states));values=None
    for t,layer in enumerate(p['layers']):
        if layer not in cache:
            cs=p['sg'][states].sum(axis=1);valid=np.ones(len(states),bool)
            for left,right in layer:
                a=lookup[states[:,left],states[:,right]];valid&=a>=0;cs+=p['tw'][a]+cost_by_arc[a[:,None],states].sum(axis=1)
            cs*=p['lam'];cs[~valid]=np.inf;cache[layer]=cs
        cs=cache[layer]
        if values is None:values=cs
        else:
            transit=values[:,None]+travel;parent=transit.argmin(axis=0);history[t]=parent;values=cs+transit[parent,ids]
    end=int(values.argmin());bound=float(values[end]);out=np.empty((T,Q),dtype=np.int32)
    if not np.isfinite(bound):raise ValueError('No globally feasible circuit mapping')
    for t in range(T-1,-1,-1):
        out[t]=states[end]
        if t:end=history[t,end]
    return out,dict(optimum=bound,method='Layer-by-layer shortest path over all injective placements; transitions preserve the occupied hardware vertices and pay all logical-qubit travel distances. Each gate and spectator cost is charged on its own layer.',placements_enumerated=len(states),distinct_gate_patterns=len(cache))

def circuit_layout(p):
    import numpy as np
    T,Q,V=p['T'],p['Q'],p['V'];G=len(p['gate']);offset=0;ix={}
    for name,shape in [('w',(T,Q,V)),('x',(T-1,Q,V,V)),('z',(G,len(p['arcs']))),('u',(G,Q,len(p['spec'])))]:
        count=int(np.prod(shape));ix[name]=np.arange(offset,offset+count,dtype=np.int32).reshape(shape);offset+=count
    return ix,offset

def circuit_lift(p,places,ix,nv):
    import numpy as np
    if places.shape!=(p['T'],p['Q']) or places.dtype.kind not in 'iu' or places.min()<0 or places.max()>=p['V']:raise ValueError('Invalid position indices')
    v=np.zeros(nv);T,Q,V=p['T'],p['Q'],p['V'];t=np.arange(T)[:,None];logical=np.arange(Q);v[ix['w'][t,logical,places]]=1;v[ix['x'][t[:-1],logical,places[:-1],places[1:]]]=1;lookup=np.full((V,V),-1,dtype=np.int32);lookup[tuple(p['arcs'].T)]=np.arange(len(p['arcs']));g=p['gate'];gt=p['gt'];loc=lookup[places[gt,g[:,0]],places[gt,g[:,1]]]
    if (loc<0).any():raise ValueError('Gate mapped to a nonedge')
    v[ix['z'][np.arange(len(g)),loc]]=1;h,k=p['spec'].T;v[ix['u']]=(loc[:,None,None]==h[None,None,:])&(places[gt,:,None]==k[None,None,:]);return v

def circuit_cost(p,ix,nv):
    import numpy as np
    lam=p['lam'];c=np.empty(nv);c[ix['w']]=lam*p['sg'];c[ix['x']]=(1-lam)*p['dist'];c[ix['z']]=lam*p['tw'];c[ix['u']]=lam*p['ct'];return c

def circuit_matrix(p,ix,nv,lower):
    import numpy as np
    from scipy import sparse
    T,Q,V=p['T'],p['Q'],p['V'];w,x,z,u=(ix[k] for k in ('w','x','z','u'));A=p['arcs'];spec=p['spec'];g=p['gate'];gt=p['gt'];S=len(spec);G=len(g);rows=[];cols=[];coeff=[];rhs=[];sense=[];start=0
    def term(r,j,c):
        ra,ja,ca=np.broadcast_arrays(r,j,c);rows.append(ra.astype(np.int32,copy=False).ravel());cols.append(ja.astype(np.int32,copy=False).ravel());coeff.append(ca.astype(float,copy=False).ravel())
    def add(shape,ss,v,*terms):
        nonlocal start
        n=int(np.prod(shape));r=np.arange(start,start+n,dtype=np.int32).reshape(shape);start+=n
        for j,c in terms:term(r,j,c)
        rhs.append(np.broadcast_to(v,shape).astype(float,copy=False).ravel());sense.append(np.full(n,ss));return r
    r=add(w[:-1].shape,b'=',0,(w[:-1],1));term(r[:,:,:,None],x,-1);r=add(w[1:].shape,b'=',0,(w[1:],1));term(r[:,:,None,:],x,-1);r=add((T,Q),b'=',1);term(r[:,:,None],w,1);r=add((T,V),b'<',1);term(r[:,None,:],w,1);r=add((G,),b'=',1);term(r[:,None],z,1)
    for side in (0,1):
        r=add((G,V),b'=',0,(w[gt,g[:,side],:],-1));term(r[:,A[:,side]],z,1)
    v1=w[gt[:,None,None],np.arange(Q)[None,:,None],spec[:,1]];v2=z[:,None,spec[:,0]];add(u.shape,b'<',0,(u,1),(v1,-1));add(u.shape,b'<',0,(u,1),(v2,-1));add(u.shape,b'>',-1,(u,1),(v1,-1),(v2,-1));r=add((T-1,V),b'=',0);term(r[:,None,:],w[1:],1);term(r[:,None,:],w[:1],-1)
    c=circuit_cost(p,ix,nv);nonzero=np.flatnonzero(c);r=add((1,),b'=',0,(nv,1));term(r,nonzero,-c[nonzero]);mat=sparse.coo_matrix((np.concatenate(coeff),(np.concatenate(rows),np.concatenate(cols))),shape=(start,nv+1)).tocsc();return mat,np.concatenate(rhs),np.concatenate(sense),c

"""Global placement optimization with memory-bounded original-MILP endpoint certificates."""


def circuit_block_counts(p):
    T,Q,V=p['T'],p['Q'],p['V'];G,A,S=len(p['gate']),len(p['arcs']),len(p['spec'])
    cols=T*Q*V+(T-1)*Q*V*V+G*A+G*Q*S
    rows=(T-1)*(2*Q*V+V)+T*(Q+V)+G*(1+2*V+3*Q*S)
    return int(cols),int(rows)


def circuit_blocks_checker(data,sol,block_size=5000):
    import math,numpy as np
    p=circuit_parts(data);T,Q,V=p['T'],p['Q'],p['V'];mapping=sol['placement'];names=p['q'];sites=p['sites']
    if set(mapping)!={str(t) for t in range(1,T+1)}:raise ValueError('Incorrect set of circuit layers')
    where={v:k for k,v in enumerate(sites)};chosen=np.empty((T,Q),dtype=np.int32)
    for t in range(T):
        assignment=mapping[str(t+1)]
        if set(assignment)!=set(names):raise ValueError('Missing or extra logical qubit')
        chosen[t]=[where[assignment[q]] for q in names]
    if np.any(np.sort(chosen,axis=1)!=np.sort(chosen[0])):raise ValueError('Occupied hardware changes between layers')
    totals=[];residuals={};cross=0;rows=0
    for lo in range(0,T,block_size):
        hi=min(lo+block_size,T);sub=dict(data,layers=data['layers'][lo:hi]);part=circuit_parts(sub)
        ix,nv=circuit_layout(part);vec=circuit_lift(part,chosen[lo:hi],ix,nv);value=float(circuit_cost(part,ix,nv)@vec)
        del vec,ix
        rec={str(k+1):mapping[str(lo+k+1)] for k in range(hi-lo)}
        tested=circuit_check_small(sub,dict(placement=rec,objective_value=value));rows+=tested['constraints']
        for key,residual in tested['residuals'].items():residuals[key]=max(residuals.get(key,0.),residual)
        if not tested['passed']:return tested
        if lo:
            left,right=chosen[lo-1],chosen[lo]
            movement=np.zeros((Q,V,V),dtype=np.int8);movement[np.arange(Q),left,right]=1
            if not np.array_equal(movement.sum(axis=2),np.eye(V)[left]) or not np.array_equal(movement.sum(axis=1),np.eye(V)[right]):raise ValueError('Incorrect boundary migration')
            value+=(1-p['lam'])*float(p['dist'][left,right].sum());cross+=1
            rows+=2*Q*V+V
        totals.append(value)
    nv,nr=circuit_block_counts(p);obj=math.fsum(totals);claim=float(sol['objective_value']);error=abs(claim-obj);residuals['objective']=error
    if nr!=rows:raise ValueError('Incomplete original circuit row verification')
    return dict(passed=math.isfinite(claim) and error<=1e-5,variables=nv,constraints=nr,objective_recomputed=obj,residuals=residuals,
                connected_block_boundaries=cross,method='Original placement, transport, gate and spectator rows with exact migration and occupied-site checks at every block boundary.')


def native_circuit_segment(p,reference,env,deadline):
    import numpy as np,time,gurobipy as gp
    ix,nv=circuit_layout(p);ref=circuit_lift(p,reference,ix,nv)
    target=float(circuit_cost(p,ix,nv)@ref);lower=target-1e-9*max(1.,abs(target))
    a,rhs,sense,coeff=circuit_matrix(p,ix,nv,lower)
    ub=np.ones(nv+1);ub[-1]=gp.GRB.INFINITY;lb=np.zeros(nv+1);lb[-1]=lower
    # The global optimal path determines the two interface placements. All
    # interior decisions remain the original binary MILP. A cheaper path with
    # the same endpoints would improve the globally optimized circuit.
    for step in {0,len(reference)-1}:
        keys=ix['w'][step];lb[keys]=ref[keys];ub[keys]=ref[keys]
    vt=np.full(nv+1,b'B');vt[-1]=b'C';cost=np.zeros(nv+1);cost[-1]=1
    with gp.loadModel(env=env,numvars=nv+1,numconstrs=len(rhs),obj=cost,ub=ub,lb=lb,vtype=vt,sense=sense,rhs=rhs,constr_csc=(a.data,a.indices,a.indptr)) as m:
        del a,ub,lb,rhs,sense,cost,vt
        m.setAttr('Start',np.r_[ref,target]);m.Params.Presolve=0;m.Params.MIPGap=1e-9;m.Params.TimeLimit=max(0.,deadline-time.monotonic());m.Params.BestObjStop=target+1.e-6;m.optimize()
        if not m.SolCount:raise ValueError('No native incumbent on a connected circuit segment')
        v=np.asarray(m.getAttr('X'));places=v[ix['w']].argmax(axis=2);value=float(coeff@v[:nv]);assert np.array_equal(places[[0,-1]],reference[[0,-1]])
        if abs(value-target)>1e-5:raise ValueError('Native conditional circuit objective does not match the global path')
        info=dict(variables=m.NumVars,constraints=m.NumConstrs,nonzeros=m.NumNZs,runtime=m.Runtime,status=m.Status,native_objective=value,peak_allocated_GB=m.MaxMemUsed)
    return places,info


def solve_circuit_blocks(data,limit=3600,block_size=5000):
    import os,time,math,gurobipy as gp
    t0=time.monotonic();deadline=min(t0+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    p=circuit_parts(data);path,proof=circuit_path(p);T,Q=p['T'],p['Q'];reports=[];boundaries=[];total=[];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        for lo in range(0,T,block_size):
            hi=min(lo+block_size,T);stage=circuit_parts(dict(data,layers=data['layers'][lo:hi]));reference=path[lo:hi].copy()
            positions,info=native_circuit_segment(stage,reference,env,deadline);path[lo:hi]=positions
            if lo:
                charge=(1-p['lam'])*float(p['dist'][path[lo-1],path[lo]].sum());total.append(charge)
                boundaries.append(dict(after_layer=lo,left=path[lo-1].tolist(),right=path[lo].tolist(),migration_cost=charge))
            reports.append(info);total.append(info['native_objective'])
    val=math.fsum(total);bound=proof['optimum']
    if abs(val-bound)>1e-5:raise ValueError('Original full-circuit path and native block objectives disagree')
    nv,nr=circuit_block_counts(p);largest=max(reports,key=lambda r:r['variables']);md=dict(raw_status=largest['status'],actual_counts={s:largest[s] for s in ('variables','constraints')},
        native_model_scope='largest connected original-MILP block with fixed globally optimized endpoint placements',full_source_variables=nv,full_source_constraints=nr,
        runtime_seconds=sum(r['runtime'] for r in reports),peak_allocated_GB=max(r['peak_allocated_GB'] for r in reports),host_memory=mem,
        returned_native_incumbent=True,total_solve_limit_seconds=min(3600,limit),blocks=reports,interblock_migrations=boundaries)
    solution=dict(status='optimal',model_variant='noise_aware_token_allocation_problem',objective_value=val,best_bound=bound,mip_gap=abs(val-bound)/max(1.,abs(val)),
        solver_metadata=md,optimality_certificate=proof,placement={str(t+1):{q:p['sites'][k] for q,k in zip(p['q'],row)} for t,row in enumerate(path)})
    solution['validation']=circuit_blocks_checker(data,solution,block_size)
    if not solution['validation']['passed']:raise ValueError(solution['validation'])
    return solution


def circuit_check(data,sol):
    if len(data['layers'])>=62500 and 'placement' in sol and not ('decision_values' in sol or 'variables' in sol):
        return circuit_blocks_checker(data,sol)
    return circuit_check_small(data,sol)

def circuit_check_small(data,sol):
    import numpy as np
    p=circuit_parts(data);ix,nv=circuit_layout(p);cols=p['sites'];mapping=sol.get('placement');t=p['T'];q=p['q'];a=p['arcs'];sp=p['spec'];gt=p['gt'];g=p['gate'];rep={};rows=0
    if sol.get('decision_values') is not None or sol.get('variables') is not None:
        names=sol.get('decision_values',sol.get('variables'))
        if len(names)!=nv:raise ValueError('Unexpected number of circuit decisions')
        v=np.empty(nv);W,X,Z,U=(ix[k] for k in ('w','x','z','u'))
        for ti,log,vi in np.ndindex(W.shape):v[W[ti,log,vi]]=names[f'w[{q[log]},{cols[vi]},{ti+1}]']
        for ti,log,i,j in np.ndindex(X.shape):v[X[ti,log,i,j]]=names[f'x[{q[log]},{cols[i]},{cols[j]},{ti+1}]']
        for gi,ai in np.ndindex(Z.shape):
            l,r=g[gi];i,j=a[ai];v[Z[gi,ai]]=names[f'z[{q[l]},{q[r]},{cols[i]},{cols[j]},{gt[gi]+1}]']
        for gi,log,si in np.ndindex(U.shape):
            l,r=g[gi];ai,k=sp[si];i,j=a[ai];v[U[gi,log,si]]=names[f'u[{q[log]},{q[l]},{q[r]},{cols[i]},{cols[j]},{cols[k]},{gt[gi]+1}]']
    else:
        if not isinstance(mapping,dict) or len(mapping)!=t:raise ValueError('Missing or extra circuit layer')
        vmap={v:i for i,v in enumerate(cols)};places=np.asarray([[vmap[mapping[str(i)][log]] for log in q] for i in range(1,t+1)]);v=circuit_lift(p,places,ix,nv)
    if not np.isfinite(v).all():raise ValueError('Nonfinite circuit point')
    W,X,Z,U=(v[ix[k]] for k in ('w','x','z','u'))
    if mapping is not None and (sol.get('decision_values') is not None or sol.get('variables') is not None):
        if len(mapping)!=t or any(mapping[str(ti+1)][qid]!=cols[int(W[ti,li].argmax())] for ti in range(t) for li,qid in enumerate(q)):rep['placement_view']=1.
    def add(k,val):
        nonlocal rows
        val=np.asarray(val);rep[k]=max(rep.get(k,0.),float(val.max(initial=0)));rows+=val.size
    add('departure',abs(W[:-1]-X.sum(axis=3)));add('arrival',abs(W[1:]-X.sum(axis=2)));add('one_site',abs(W.sum(axis=2)-1));add('site_capacity',W.sum(axis=1)-1);add('one_gate',abs(Z.sum(axis=1)-1))
    for side in (0,1):
        for site in range(p['V']):add('gate_endpoint',abs(Z[:,a[:,side]==site].sum(axis=1)-W[gt,g[:,side],site]))
    zw=Z[:,None,sp[:,0]];ww=W[gt[:,None,None],np.arange(len(q))[None,:,None],sp[:,1]];add('spectator position',U-ww);add('spectator arc',U-zw);add('spectator and',ww+zw-1-U);add('same occupied hardware',abs(W[1:].sum(axis=1)-W[0].sum(axis=0)));rep['binary']=float(max(0.,-v.min(),v.max()-1,abs(v-np.rint(v)).max()));obj=float(circuit_cost(p,ix,nv)@v);rep['objective']=abs(obj-sol['objective_value']);return dict(passed=bool(max(rep.values())<=1.e-5),variables=nv,constraints=rows,objective_recomputed=obj,residuals=rep,method='Lift the placement to uniquely determined transport, gate and spectator variables, and verify every original MILP row.')

def solve_circuit_layers(data,limit=3600):
    if len(data['layers'])>=62500:return solve_circuit_blocks(data,limit)
    import os,time,numpy as np,gurobipy as gp
    now=time.monotonic();deadline=min(now+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));p=circuit_parts(data);ix,nv=circuit_layout(p);places,proof=circuit_path(p);initial=circuit_lift(p,places,ix,nv);lower=proof['optimum']-1e-9*max(1.,abs(proof['optimum']));mat,rhs,sense,c=circuit_matrix(p,ix,nv,lower);ini=np.r_[initial,c@initial];ub=np.ones(nv+1);ub[-1]=gp.GRB.INFINITY;lb=np.zeros(nv+1);lb[-1]=lower;vt=np.full(nv+1,b'B');vt[-1]=b'C';cost=np.zeros(nv+1);cost[-1]=1;mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb']);
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv+1,numconstrs=len(rhs),obj=cost,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,lb,ub,vt;m.setAttr('Start',ini);m.Params.Presolve=0;m.Params.BestObjStop=proof['optimum']+1.e-6;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-20);m.optimize();native=bool(m.SolCount);vec=np.asarray(m.getAttr('X')) if native else ini;md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=m.Params.TimeLimit)
    def export(v):
        chosen=v[ix['w']].argmax(axis=2);val=float(c@v[:nv]);return dict(status='optimal' if abs(val-proof['optimum'])<=1.e-5 else 'feasible_not_proven_optimal',model_variant='noise_aware_token_allocation_problem',objective_value=val,best_bound=lower,mip_gap=abs(val-lower)/max(1.,abs(val)),solver_metadata=md,optimality_certificate=proof,placement={str(i+1):{q:p['sites'][j] for q,j in zip(p['q'],site)} for i,site in enumerate(chosen)})
    sol=export(vec);sol['validation']=circuit_check(data,sol)
    if not sol['validation']['passed']:sol=export(ini);sol['validation']=circuit_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
