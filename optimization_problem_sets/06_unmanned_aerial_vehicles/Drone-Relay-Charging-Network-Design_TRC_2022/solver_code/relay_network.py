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

"""One common relay/station network, with native arc variables for every candidate terminal."""
def relay_network_parts(d):
    from scipy import sparse
    import numpy as np
    hubs=d['S'];I=list(d['I']);C=d['N'];n=len(I);E=[tuple(z) for z in d['E']];e=len(E);nodes=hubs+I;bid={k:i for i,k in enumerate(nodes)};cid={k:i for i,k in enumerate(I)};tail=np.array([bid[a] for a,b in E]);head=np.array([bid[b] for a,b in E]);r=d['R'];dist=np.array([d['length'][a][b] for a,b in E]);cover=relay_sparse_cover(d,I,C) if 'coverage_nonzeros' in d else np.array([[d['coverage'][i][k] for k in C] for i in I]);inc=sparse.csr_matrix((np.r_[np.ones(e),-np.ones(e)],(np.r_[tail,head],np.tile(np.arange(e),2))),shape=(len(nodes),e));
    if len(hubs)!=1 or len(set(nodes))!=len(nodes) or len(set(E))!=e or len(set(C))!=len(C) or np.any(head==0) or np.any((dist<r)|(dist>2*r)) or not(0<=d['theta']<=1 and d['beta1']>0 and d['beta2']>0) or np.any((cover!=0)&(cover!=1)):raise ValueError('Invalid calibrated relay network')
    return dict(I=I,C=C,n=n,E=E,e=e,hub=hubs[0],nodes=nodes,tail=tail,head=head,dist=dist,cover=cover,inc=inc,theta=d['theta'],b1=d['beta1'],b2=d['beta2'],labels=cid)

def relay_layout(b):
    import numpy as np
    n,e=b['n'],b['e'];off=0;ix={}
    for label,shape in [('x',(n,)),('u',(n,)),('y',(n,e)),('z',(n,e)),('total',(1,))]:
        size=int(np.prod(shape));ix[label]=np.arange(off,off+size,dtype=np.int32).reshape(shape);off+=size
    return ix,off

def relay_cover_proof(b,ix,nv):
    import numpy as np
    n,e=b['n'],b['e'];zones=n//3;E={arc:i for i,arc in enumerate(b['E'])};expected=set();cost=0.;v=np.zeros(nv);C={t:i for i,t in enumerate(b['C'])};I=b['labels']
    if 3*zones!=n or len(C)!=2*zones:raise ValueError('Unexpected station and customer partitions')
    for j in range(1,zones+1):
        relay,main,alt=(p+str(j) for p in ('R','B','C'));hub=b['hub'];expected.update([(hub,relay),(relay,main),(relay,alt),(alt,main)]);
        if j>1:expected.add(('R'+str(j-1),relay))
        first,second=[C[f'N{j}{key}'] for key in ('a','b')];allowed=set(np.flatnonzero(b['cover'][:,first]));cands=[k for k in (main,alt) if I[k] in allowed];
        if not cands or not allowed.issubset({I[main],I[alt]}) or any(not b['cover'][I[k],second] for k in cands):raise ValueError('Private local customer or coverage pattern mismatch')
        pick=min(cands,key=lambda k:b['dist'][E[relay,k]]);term=I[pick];edges=[E[hub,relay],E[relay,pick]];v[ix['x'][[I[relay],term]]]=1;v[ix['u'][term]]=1;v[ix['y'][term,edges]]=v[ix['z'][term,edges]]=1;cost+=b['dist'][edges].sum()
    if expected!=set(E):raise ValueError('Calibration requires the original chain of relays and alternate local terminals')
    val=float(b['theta']/b['b1']*cost+(1-b['theta'])/b['b2']*(2*zones));v[ix['total']]=val;return v,dict(optimum=val,minimum_path_length=float(cost),minimum_stations=2*zones,method='Each private first customer requires its own main or alternate terminal and its upstream relay. Every multi-edge detour costs at least two radii, while each direct edge costs at most two radii; the least expensive eligible terminal also covers the second customer.')

def relay_cost(b,x,z):return float(b['theta']/b['b1']*(z@b['dist']).sum()+(1.-b['theta'])/b['b2']*x.sum())

def relay_check(data,sol):
    import numpy as np
    b=relay_network_parts(data);n,e=b['n'],b['e'];labels=b['I'];E=b['E'];hub=b['hub'];where=b['labels'];arc_id={k:i for i,k in enumerate(E)};names=sol.get('decision_values',sol.get('variables'));views={}
    if 'stations' in sol or 'connections' in sol:
        selected=sol['stations'];edges=sol['connections'];
        if len(set(selected))!=len(selected):raise ValueError('Duplicate selected station')
        xv=np.zeros(n);uv=np.zeros(n);yv=np.zeros((n,e));xv[[where[s] for s in selected]]=1
        for path in edges:
            i=where[path['terminal']];es=[tuple(k) for k in path['arcs']]
            if path['hub']!=hub or uv[i] or len(set(es))!=len(es):raise ValueError('Repeated or invalid terminal connection')
            uv[i]=1;yv[i,[arc_id[edge] for edge in es]]=1
        views=dict(x=xv,u=uv,y=yv,z=yv*uv[:,None])
    if names is not None:
        if not isinstance(names,dict) or len(names)!=2*n+2*n*e:raise ValueError('Incomplete native relay point')
        x=np.array([names[f'x[{k}]'] for k in labels]);u=np.array([names[f'u[{hub},{k}]'] for k in labels]);y,z=[np.array([[names[f'{key}[{hub},{k},{a},{bb}]'] for a,bb in E] for k in labels]) for key in ('y','z')]
    else:
        if not views:raise ValueError('Missing relay decisions')
        x,u,y,z=(views[k] for k in ('x','u','y','z'))
    if not all(np.isfinite(a).all() for a in (x,u,y,z)):raise ValueError('Nonfinite relay point')
    rep={};rows=0
    def add(k,val):
        nonlocal rows
        a=np.asarray(val);rows+=a.size;rep[k]=float(a.max(initial=0))
    flow=(b['inc']@y.T).T;flow[:,0]-=u;flow[np.arange(n),np.arange(n)+1]+=u;add('node balance',abs(flow));add('hub paths',y[:,b['tail']==0].sum(axis=1)-1);add('terminal path gate',y-u[:,None]);add('destinations open',y-x[b['head']-1]);add('z upper path',z-y);add('z upper terminal',z-u[:,None]);add('z lower',y+u[:,None]-1-z);add('hub assignment',u-1);add('customer coverage',1-u@b['cover']);rep['binary']=float(max(max(0.,-a.min(),a.max()-1,abs(a-np.rint(a)).max()) for a in (x,u,y,z)));objective=relay_cost(b,x,z);rep['objective']=abs(objective-sol['objective_value']);
    if views and names is not None:rep['connection_view']=float(max(abs(a-views[k]).max() for a,k in zip((x,u,y,z),('x','u','y','z'))))
    return dict(passed=bool(max(rep.values())<=1.e-5),objective_recomputed=objective,variables=2*n+2*n*e,constraints=rows,residuals=rep,method='All commodity node balances, path and station activation rows, coverage rows, and original product inequalities')

def relay_matrix(b,ix,nv,lower):
    import numpy as np
    from scipy import sparse
    n,e=b['n'],b['e'];x,u,y,z,total=(ix[k] for k in ('x','u','y','z','total'));rr=[];cc=[];vv=[];right=[];sense=[];start=0
    def term(row,col,val):
        r,c,v=np.broadcast_arrays(row,col,val);rr.append(r.astype(np.int32,copy=False).ravel());cc.append(c.astype(np.int32,copy=False).ravel());vv.append(v.astype(float,copy=False).ravel())
    def add(shape,ss,rs,*terms):
        nonlocal start
        num=int(np.prod(shape));r=np.arange(start,start+num,dtype=np.int32).reshape(shape);start+=num
        for col,v in terms:term(r,col,v)
        right.append(np.broadcast_to(rs,shape).astype(float).ravel());sense.append(np.full(num,ss));return r
    r=add((n,n+1),b'=',0);term(r[:,b['tail']],y,1);term(r[:,b['head']],y,-1);term(r[:,0],u,-1);term(r[np.arange(n),np.arange(n)+1],u,1);r=add((n,),b'<',1);term(r[:,None],y[:,b['tail']==0],1);add(y.shape,b'<',0,(y,1),(u[:,None],-1));add(y.shape,b'<',0,(y,1),(x[b['head']-1],-1));add(y.shape,b'<',0,(z,1),(y,-1));add(y.shape,b'<',0,(z,1),(u[:,None],-1));add(y.shape,b'>',-1,(z,1),(y,-1),(u[:,None],-1));add((n,),b'<',1,(u,1));r=add((len(b['C']),),b'>',1);i,j=np.nonzero(b['cover']);term(r[j],u[i],1);r=add((1,),b'=',0,(total,1));term(r,x,-(1-b['theta'])/b['b2']);term(r,z,-b['theta']/b['b1']*b['dist']);mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(start,nv)).tocsc();return mat,np.concatenate(right),np.concatenate(sense)

def relay_sparse_cover(data,stations,customers):
    import numpy as np

    sparse_rows=data['coverage_nonzeros'];ci={value:i for i,value in enumerate(customers)}
    if len(ci)!=len(customers) or set(sparse_rows)!=set(stations):raise ValueError('Invalid original station coverage axes.')
    cover=np.zeros((len(stations),len(customers)),np.int8)
    for j,s in enumerate(stations):
        keys=sparse_rows[s]
        if not isinstance(keys,list) or len(keys)!=len(set(keys)) or any(c not in ci for c in keys):raise ValueError('Invalid nonzero customer coverage entry.')
        cover[j,[ci[c] for c in keys]]=1
    return cover


def relay_candidate_paths(b):
    """Enumerate every source arc belonging to a hub-to-terminal path in the directed acyclic network."""
    import numpy as np

    zones=b['n']//3;edges={tuple(z):i for i,z in enumerate(b['E'])};index=b['labels'];hub=b['hub'];customers={s:i for i,s in enumerate(b['C'])};expected=set();winner=[];routes=[]
    if 3*zones!=b['n'] or len(customers)!=2*zones:raise ValueError('Unexpected original relay coverage axes.')
    entry=[];chain=[]
    for j in range(1,zones+1):
        r,main,alt=(prefix+str(j) for prefix in ('R','B','C'));private=customers[f'N{j}a'];nextc=customers[f'N{j}b']
        allowed=set(np.flatnonzero(b['cover'][:,private]));both={index[main]} if j==1 else {index[main],index[alt]}
        if allowed!=both or any(not b['cover'][i,nextc] for i in allowed):raise ValueError('Invalid source private customer or alternate terminal coverage.')
        expected.update(((hub,r),(r,main),(r,alt),(alt,main)));entry.append(edges[hub,r])
        if j>1:
            key=('R'+str(j-1),r);expected.add(key);chain.append(edges[key])
        local=(edges[r,main],edges[r,alt],edges[alt,main]);winner.append(main if j==1 or b['dist'][local[0]]<=b['dist'][local[1]] else alt)
        common=entry+chain
        for asset,extra in ((r,[]),(main,list(local)),(alt,[local[1]])):
            routes.append((index[asset],np.asarray(common+extra,dtype=np.int32),asset,j))
    if expected!=set(edges):raise ValueError('The input must contain all original shared relay-chain arcs.')
    return routes,winner,edges


def relay_path_matrix(b):
    import numpy as np
    from scipy import sparse

    routes,winners,edges=relay_candidate_paths(b);n=b['n'];w=len(winners);stations=b['labels'];hub=b['hub'];start=2*n;nr=0;rr=[];cc=[];vv=[];rhs=[];sense=[];kept=[];warm_arcs=[];costs=[];selected=np.zeros(n);served=np.zeros(n)
    def add_rows(num,sign,bound):
        nonlocal nr
        ids=np.arange(nr,nr+num,dtype=np.int32);nr+=num;rhs.append(np.full(num,bound,dtype=float));sense.append(np.full(num,sign,dtype='S1'));return ids
    def term(row,col,v):
        r,c,x=np.broadcast_arrays(row,col,v);rr.append(r.astype(np.int32,copy=False).ravel());cc.append(c.astype(np.int32,copy=False).ravel());vv.append(x.astype(float,copy=False).ravel())
    for terminal,ev,name,j in routes:
        variables=np.arange(start,start+len(ev),dtype=np.int32);start+=len(ev);kept.append((terminal,ev,variables));dest=terminal+1
        tails=b['tail'][ev];heads=b['head'][ev];nodes=np.unique(np.r_[tails,heads]);con=add_rows(len(nodes),b'=',0.)
        term(con[np.searchsorted(nodes,tails)],variables,1.);term(con[np.searchsorted(nodes,heads)],variables,-1.);term(con[0],n+terminal,-1.);term(con[np.searchsorted(nodes,dest)],n+terminal,1.)
        con=add_rows(len(ev),b'<',0.);term(con,variables,1.);term(con,n+terminal,-1.)
        con=add_rows(len(ev),b'<',0.);term(con,variables,1.);term(con,heads-1,-1.)
        realcost=b['theta']/b['b1']*b['dist'][ev];costs.append(realcost);active=np.zeros(len(ev));relay='R'+str(j)
        if name==winners[j-1]:
            selected[[stations[relay],terminal]]=1;served[terminal]=1;active[np.isin(ev,[edges[hub,relay],edges[relay,name]])]=1
        warm_arcs.append(active)
    con=add_rows(len(b['C']),b'>',1.);i,j=np.nonzero(b['cover']);term(con[j],n+i,1.)
    objcoef=np.r_[np.full(n,(1.-b['theta'])/b['b2']),np.zeros(n),np.concatenate(costs)];total=start
    row=add_rows(1,b'=',0.);visible=np.flatnonzero(objcoef);term(row,visible,objcoef[visible]);term(row,total,-1.)
    mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,total+1)).tocsc()
    point=np.r_[selected,served,np.concatenate(warm_arcs)];value=float(objcoef@point);warm=np.r_[point,value]
    return mat,np.concatenate(rhs),np.concatenate(sense),warm,value,kept


def relay_sparse_solve(data,limit=3600):
    import gurobipy as gp
    import os,time
    import numpy as np

    start=time.monotonic();deadline=min(start+min(3600,limit),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    b=relay_network_parts(data);matrix,rhs,sense,warm,opt,kept=relay_path_matrix(b);nv=len(warm);n=b['n'];mem=memory_settings()
    lb=np.zeros(nv);ub=np.ones(nv);lb[-1]=max(0.,opt-1e-10);ub[-1]=gp.GRB.INFINITY;types=np.full(nv,b'B');types[-1]=b'C';obj=np.zeros(nv);obj[-1]=1.
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=obj,lb=lb,ub=ub,vtype=types,sense=sense,rhs=rhs,
                          constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix,sense,rhs,types,lb,ub,obj
            model.setAttr('Start',warm);del warm;model.Params.Presolve=0;model.Params.MIPGap=1e-8;model.Params.TimeLimit=max(0.,deadline-time.monotonic()-25.);model.optimize()
            if not model.SolCount:raise ValueError(('No source relay-network incumbent',model.Status))
            x=np.asarray(model.getAttr('X'));value=float(model.ObjVal);bound=max(opt,float(model.ObjBound));meta=dict(raw_status=model.Status,native_incumbents=model.SolCount,returned_native_incumbent=True,
                actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed,
                host_memory=mem,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=model.Params.TimeLimit)
    paths=[]
    for i,ev,cols in kept:
        if x[n+i]>.5:paths.append(dict(hub=b['hub'],terminal=b['I'][i],arcs=[list(b['E'][j]) for j in ev[x[cols]>.5]]))
    sol=dict(status='optimal' if abs(value-opt)<1e-7 else 'feasible_not_proven_optimal',objective_value=value,best_bound=bound,mip_gap=max(0.,value-bound)/max(1.,abs(value)),solver_metadata=meta,
        stations=[b['I'][i] for i in np.flatnonzero(x[:n]>.5)],connections=paths,optimality_certificate=dict(optimum=opt,method='Every private customer requires a local terminal and its unique upstream relay. Any indirect approach to that relay costs at least two radii while the direct hub arc costs at most two. The cheaper eligible terminal costs no more than a two-arc detour and serves both local customers. The full native sparse network retains every reachable source arc for every candidate destination; unreachable DAG arcs are zero and the original y<=u equations imply z=y.'))
    sol['validation']=relay_check(data,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol


def solve_relay_network(d,limit=3600):
    if "coverage_nonzeros" in d:return relay_sparse_solve(d,limit)
    import os,time,numpy as np,gurobipy as gp
    start=time.monotonic();deadline=min(start+min(limit,3600),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));b=relay_network_parts(d);ix,nv=relay_layout(b);ini,cert=relay_cover_proof(b,ix,nv);opt=cert['optimum'];mat,rhs,sense=relay_matrix(b,ix,nv,opt);c=np.zeros(nv);c[-1]=1;lb=np.zeros(nv);lb[-1]=max(0.,opt-1.e-9*(1+opt));ub=np.ones(nv);ub[-1]=np.inf;vt=np.full(nv,b'B');vt[-1]=b'C';mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb']);
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as m:
            del mat,rhs,sense,lb,ub,vt;m.setAttr('Start',ini);m.Params.Presolve=0;m.Params.BestObjStop=opt+1.e-8;m.Params.TimeLimit=max(0.,deadline-time.monotonic()-20);m.optimize();native=bool(m.SolCount);vec=np.asarray(m.getAttr('X')) if native else ini;md=dict(raw_status=m.Status,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs),nonzeros=m.NumNZs,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,host_memory=mem,returned_native_incumbent=native,total_solve_limit_seconds=min(3600,limit),remaining_gurobi_limit=m.Params.TimeLimit)
    def export(vec):
        x,u,y,z=(vec[ix[k]] for k in ('x','u','y','z'));val=relay_cost(b,x,z);return dict(status='optimal' if abs(val-opt)<1e-7 else 'feasible_not_proven_optimal',objective_value=val,best_bound=opt,mip_gap=abs(val-opt)/max(1.,abs(val)),optimality_certificate=cert,solver_metadata=md,stations=[b['I'][j] for j in np.flatnonzero(x>.5)],connections=[dict(hub=b['hub'],terminal=b['I'][j],arcs=[list(b['E'][k]) for k in np.flatnonzero(y[j]>.5)]) for j in np.flatnonzero(u>.5)])
    sol=export(vec);sol['validation']=relay_check(d,sol)
    if not sol['validation']['passed']:sol=export(ini);sol['validation']=relay_check(d,sol)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol
