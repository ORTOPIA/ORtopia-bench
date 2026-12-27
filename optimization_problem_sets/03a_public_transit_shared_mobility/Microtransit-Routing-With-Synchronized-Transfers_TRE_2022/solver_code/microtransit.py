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

"""Sparse repetition of individual passenger equations on a single shared fleet and road network."""
def transit_capture(data,raw):
    import gurobipy as gp,numpy as np
    req=data['requests'];axes={};groups={};requests=[]
    for i,v in enumerate(req):
        k=(v['p_r'],v['d_r'],v['q_r']);groups.setdefault(k,[]).append(i);requests.append(v['id'])
    if len(set(requests))!=len(requests):raise ValueError('Repeated passenger id')
    net=data['network'];N=len(net['nodes']);K=len(data['vehicles']);A=len(net['A'])
    if N!=4 or K!=2 or not req:raise ValueError('Expected the generated two-bus four-stop corridor')
    shared_kinds={'X','TV','U','S','Z'};row_layout=[]
    for kind,count in [('global',2*K+(N-2)*K),('individual',N),('sum',A*K),('individual',A),('sum',K),('individual',A+1),('global',K+N*K+7*A*K),('individual',K+1+3*K+3*N*K*(K-1)),('sum',N*K),('individual',2*N*K*(K-1))]:row_layout.extend([kind]*count)
    misc={}
    for k,ids in groups.items():
        mini=dict(data,requests=[dict(id=1,p_r=k[0],d_r=k[1],q_r=k[2])]);model=raw(mini,return_model=True);model.update();vars=model.getVars();names=[v.VarName for v in vars];g=np.array([name.split('[')[0] in shared_kinds for name in names]);loc=~g;template=model.getA().tocsr();terms=np.array(row_layout);rg=terms!='individual';rl=~rg
        if template.shape!=(len(row_layout),len(names)):raise ValueError('Original model row order or structure has changed')
        rb=np.asarray(model.getAttr('RHS'));sense=np.asarray(model.getAttr('Sense'),dtype='S1');lb=np.asarray(model.getAttr('LB'));ub=np.asarray(model.getAttr('UB'));obj=np.asarray(model.getAttr('Obj'));vtype=np.asarray(model.getAttr('VType'),dtype='S1');axes[k]=dict(ids=np.asarray(ids),names=list(np.asarray(names)[loc]),g2i=template[rl][:,g],i2i=template[rl][:,loc],i2g=template[rg][:,loc],lb=lb[loc],ub=ub[loc],obj=obj[loc],vt=vtype[loc],rhs=rb[rl],sense=sense[rl]);gg=template[rg][:,g];common=dict(names=list(np.asarray(names)[g]),g2g=gg,rhs=rb[rg],sense=sense[rg],lb=lb[g],ub=ub[g],obj=obj[g],vt=vtype[g])
        if misc:
            if misc['names']!=common['names'] or (gg!=misc['g2g']).nnz or not np.array_equal(misc['rhs'],common['rhs']):raise ValueError('Shared road or fleet equations differ between passengers')
        else:misc=common
        model.dispose()
    return misc,axes

def transit_templates(data,common,axes):
    import numpy as np,itertools
    net=data['network'];arc=[tuple(z) for z in net['A']];cost=np.asarray(net['c_ij']);time=np.asarray(net['t_ij']);P=data['parameters'];N=[v['id'] for v in net['nodes']];K=[v['id'] for v in data['vehicles']]
    if N!=[1,2,3,4] or K!=[1,2] or any(v['O_k']!=1 or v['D_k']!=4 for v in data['vehicles']) or np.min(cost)<0 or min(P[k] for k in ['alpha','beta','theta','delta'])<0:raise ValueError('Unexpected corridor axes or negative objective weights')
    routes=[]
    for h in (0,1,2):
        for mid in itertools.permutations([2,3],h):
            path=(1,*mid,4)
            if all(leg in arc for leg in zip(path,path[1:])):routes.append(path)
    # Feasible vehicle paths include every simple road path; positive travel time
    # excludes cycles in the original symmetric arc clock equations.
    def cname(k,*ix):return f'{k}['+','.join(map(str,ix))+']'
    def repeated_vector(names,v):return np.asarray([v.get(str(x),0.) for x in names])
    reduced=[];upper=float('inf');best=None;lb=float('inf')
    for paths in itertools.product(routes,repeat=2):
        clocks=[];edges=[];cv={};base=0.
        for k,path in zip(K,paths):
            stamp={path[0]:0.};edge=set(zip(path,path[1:]))
            for a,b in zip(path,path[1:]):
                stamp[b]=stamp[a]+time[a-1,b-1];base+=P['alpha']*cost[a-1,b-1];cv[cname('X',a,b,k)]=1.;cv[cname('Z',a,b,k)]=cv[cname('Z',b,a,k)]=stamp[b]
            for a,c in stamp.items():cv[cname('TV',a,k)]=c
            clocks.append(stamp);edges.append(edge)
        total=base;lo=base;rows={};seat=np.zeros((2,len(arc)));ok=True
        for tag,g in axes.items():
            p,d,q=tag;poss=[]
            for h in range(len(N)-1):
                for mid in itertools.permutations([u for u in [1,2,3] if u not in (p,d)],h):
                    walk=(p,*mid,d);legs=list(zip(walk,walk[1:]))
                    if not all(leg in arc for leg in legs):continue
                    for ass in itertools.product(range(2),repeat=len(legs)):
                        if not all(leg in edges[k] for k,leg in zip(ass,legs)):continue
                        passenger=P['beta']*q*clocks[ass[0]][p]+P['theta']*q*sum(cost[a-1,b-1] for a,b in legs);sync=all(clocks[ass[h-1]][walk[h]]==clocks[ass[h]][walk[h]] for h in range(1,len(ass)));poss.append((passenger,sync,walk,ass))
            if not poss:ok=False;lo=float('inf');break
            lo+=len(g['ids'])*min(v[0] for v in poss);valid=[x for x in poss if x[1]]
            if not valid:ok=False;continue
            gain,_,walk,ass=min(valid,key=lambda v:(v[0],len(v[2]),v[2],v[3]));total+=len(g['ids'])*gain;v={};v[cname('V',K[ass[0]],1)]=1;v[cname('W',K[ass[0]],1)]=clocks[ass[0]][p];stamp=clocks[ass[0]][p];v[cname('TP',p,1)]=stamp
            for h,((a,b),k) in enumerate(zip(zip(walk,walk[1:]),ass)):
                v[cname('Y',a,b,K[k],1)]=1;seat[k,arc.index((a,b))]+=q*len(g['ids']);stamp+=time[a-1,b-1];v[cname('TP',b,1)]=stamp
                if h and k!=ass[h-1]:v[cname('F',1,a,K[ass[h-1]],K[k])]=1
            rows[tag]=repeated_vector(g['names'],v)
        lb=min(lb,lo)
        if ok and all(seat[k].max()<=data['vehicles'][k]['u_k'] for k in range(2)) and total<upper:
            upper=total;best=repeated_vector(common['names'],cv),rows,seat.max(axis=1).astype(int).tolist()
    if best is None:raise ValueError('No constructive shared fleet solution')
    return *best,lb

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


def transit_check(data,sol,raw):
    return _check_reported_objective(sol, _audit_transit_check(data,sol,raw))


def _audit_transit_check(data,sol,raw):
    import numpy as np
    common,axes=transit_capture(data,raw);assignment=sol.get('transit_values');dv=sol.get('decision_values',sol.get('variables'));peak=0.;bad={}
    def compare(k,error):
        nonlocal peak
        v=float(np.max(error,initial=0.))
        if not np.isfinite(v):raise ValueError('Nonfinite transit data or assignment')
        peak=max(v,peak)
        if v>1e-5:bad[k]=v
    def domain(x,vals):
        if not np.isfinite(x).all():raise ValueError('Nonfinite transit variable')
        compare('lower_bound',vals['lb']-x);compare('upper_bound',x-vals['ub']);mask=vals['vt']==b'B';compare('integrality',np.abs(x[...,mask]-np.rint(x[...,mask])))
    def rows(act,g):
        vals=act-g['rhs'];sg=g['sense'];compare('linear_rows',np.where(sg==b'=',np.abs(vals),np.where(sg==b'<',vals,-vals)))
    def remap(name,rid):
        import re
        p,x=name[:-1].split('[');ix=x.split(',');pos={'Y':3,'TP':1,'F':0,'V':1,'W':1}[p];ix[pos]=str(rid);return p+'['+','.join(ix)+']'
    try:
        if dv is None:
            if not assignment:raise ValueError('Missing transit decisions')
            first=np.asarray(assignment['shared'],float)
            if assignment['shared_names']!=common['names']:raise ValueError('Wrong shared transit axes')
        else:first=np.array([dv[n] for n in common['names']],float)
        domain(first,common);actual=common['g2g']@first;obj=first@common['obj'];count=len(first);nrows=len(common['rhs'])
        for t,g in axes.items():
            ids=g['ids'];names=g['names'];N=len(ids)
            if dv is not None:val=np.array([[dv[remap(name,data['requests'][i]['id'])] for name in names] for i in ids],float)
            else:
                payload=assignment['by_request_type'][','.join(map(str,t))]
                if payload['names']!=names:raise ValueError('Wrong individual decision axes')
                val=np.asarray(payload['values'],float)
                if val.shape==(len(names),):val=np.broadcast_to(val,(N,len(names)))
                if val.shape!=(N,len(names)):raise ValueError('Wrong individual decision length')
            domain(val,g);rows((g['i2i']@val.T).T+g['g2i']@first,g);tot=val.sum(axis=0);actual+=g['i2g']@tot;obj+=g['obj']@tot;count+=N*len(names);nrows+=N*len(g['rhs'])
        rows(actual,common)
        return dict(passed=bool(peak<=1e-5),method='every_original_transfer_road_capacity_vehicle_and_passenger_constraint',variables=count,constraints=nrows,objective_recomputed=float(obj),max_violation=peak,violations=bad)
    except (ValueError,KeyError,TypeError,IndexError) as exc:return dict(passed=False,method='every_original_transfer_road_capacity_vehicle_and_passenger_constraint',error=str(exc))
def solve_transit_fleet(data,raw,time_limit=3600):
    import time,os,numpy as np,gurobipy as gp
    from scipy import sparse
    begin=time.monotonic();limit=min(3600.,float(time_limit));deadline=min(begin+limit,float(os.getenv('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')));common,axes=transit_capture(data,raw);first,individual,seat,lower=transit_templates(data,common,axes);terms=list(axes.items());K=len(terms);blocks=[[None]*(K+1) for _ in range(K+1)];blocks[0][0]=common['g2g'];rhs=[common['rhs']];sense=[common['sense']];lb=[common['lb']];ub=[common['ub']];vtype=[common['vt']];obj=[common['obj']];warm=[first];n0=len(first)
    for j,(tag,g) in enumerate(terms,1):
        N=len(g['ids']);one=sparse.csr_matrix(np.ones((N,1)));blocks[0][j]=sparse.kron(one.T,g['i2g'],format='csc');blocks[j][0]=sparse.kron(one,g['g2i'],format='csc');blocks[j][j]=sparse.kron(sparse.eye(N,format='csr'),g['i2i'],format='csc')
        for a in ('rhs','sense','lb','ub','vt','obj'):
            {'rhs':rhs,'sense':sense,'lb':lb,'ub':ub,'vt':vtype,'obj':obj}[a].append(np.tile(g[a],N))
        warm.append(np.tile(individual[tag],N))
    base=sparse.bmat(blocks,format='csc');del blocks;cost=np.concatenate(obj);warm=np.concatenate(warm);nv=len(cost)+1;nr=base.shape[0]+1;mat=sparse.bmat([[base,None],[sparse.csr_matrix(cost),sparse.csc_matrix([[-1.]])]],format='csc');del base;rhs=np.r_[np.concatenate(rhs),0.];sense=np.r_[np.concatenate(sense),np.array([b'='])];lb=np.r_[np.concatenate(lb),lower-1e-7];ub=np.r_[np.concatenate(ub),gp.GRB.INFINITY];vt=np.r_[np.concatenate(vtype),np.array([b'C'])];obj=np.zeros(nv);obj[-1]=1.;seedcost=cost@warm;warm=np.r_[warm,seedcost];mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,obj=obj,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,rhs,sense,lb,ub,vt,vtype;model.setAttr('Start',warm);model.Params.MIPGap=1e-8
            if seedcost-lower<1e-6:model.Params.Presolve=0
            model.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(15.,limit*.05));model.optimize()
            if not model.SolCount:raise ValueError(f'No native microtransit incumbent: {model.Status}')
            point=np.asarray(model.getAttr('X'));lbnd=model.ObjBound;md=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,host_memory=mem,peak_allocated_GB=model.MaxMemUsed,native_objective=model.ObjVal,returned_native_incumbent=True,runtime_seconds=model.Runtime,remaining_gurobi_limit=model.Params.TimeLimit,total_solve_limit_seconds=limit)
    result=dict(shared_names=common['names'],shared=point[:n0].tolist(),by_request_type={});net=data['network'];Arc=[tuple(a) for a in net['A']];loads=np.zeros((2,len(Arc)));offset=n0
    for tag,g in terms:
        N=len(g['ids']);m=len(g['names']);val=point[offset:offset+N*m].reshape(N,m);offset+=N*m;tot=val.sum(axis=0)
        for j,name in enumerate(g['names']):
            if name.startswith('Y['):
                a,b,k,r=map(int,name[2:-1].split(','));loads[k-1,Arc.index((a,b))]+=tag[2]*tot[j]
        result['by_request_type'][','.join(map(str,tag))]=dict(names=g['names'],values=val[0].tolist() if np.all(val==val[0]) else val.tolist())
    val=float(point[-1]);sol=dict(status='optimal' if md['raw_status']==2 else 'feasible_not_proven_optimal',objective_value=val,best_bound=lbnd,mip_gap=max(0.,val-lbnd)/max(abs(val),1.),transit_values=result,solver_metadata=md,peak_passenger_load=np.rint(loads.max(axis=1)).astype(int).tolist(),independent_bound=lower);sol['validation']=transit_check(data,sol,raw)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    return sol

def passenger_fleet(seed,number):
    import random
    rng=random.Random(seed);roads=[[i,j] for i in range(1,5) for j in range(1,5) if 0<abs(i-j)<=2]
    adjacent=[rng.randint(90,125)/100 for _ in range(3)]
    costs=[[sum(adjacent[min(i,j):max(i,j)])+(.4 if abs(i-j)>1 else 0.) for j in range(4)] for i in range(4)]
    groups=[(1,3)]*(8*number)+[(1,2)]*number+[(2,3)]*number;rng.shuffle(groups)
    return dict(synchronized_fleet_layout='individual-corridor-seat-v1',corridor_request_population=True,
        network=dict(nodes=[dict(id=i,x=i,y=0) for i in range(1,5)],A=roads,t_ij=[[abs(i-j) for j in range(4)] for i in range(4)],c_ij=costs),
        vehicles=[dict(id=k+1,O_k=1,D_k=4,u_k=10) for k in range(number)],
        requests=[dict(id=r+1,p_r=p,d_r=d,q_r=1) for r,(p,d) in enumerate(groups)],
        parameters=dict(alpha=1.,beta=.3,theta=.5,delta=.6,d_max=30.,M=500.))

def fleet_layout(data):
    import numpy as np
    nodes=[item['id'] for item in data['network']['nodes']];vehicles=data['vehicles'];req=data['requests']
    if nodes!=[1,2,3,4] or any(v['id']!=k+1 or v['O_k']!=1 or v['D_k']!=4 for k,v in enumerate(vehicles)):
        raise ValueError('Invalid fleet depot or node axes')
    if any(q['id']!=r+1 or q['q_r']!=1 or (q['p_r'],q['d_r']) not in ((1,3),(1,2),(2,3)) for r,q in enumerate(req)):
        raise ValueError('Invalid corridor rider')
    arcs=[tuple(a) for a in data['network']['A']];cost=np.array(data['network']['c_ij'],float);t=np.array(data['network']['t_ij'],float)
    seat=np.array([v['u_k'] for v in vehicles]);r=len(req);k=len(vehicles);n=len(nodes);e=len(arcs)
    if min(seat)<1 or len(set(arcs))!=e or any((j,i) not in arcs or t[i-1,j-1]<=0 or cost[i-1,j-1]<0 for i,j in arcs):raise ValueError('Invalid road or vehicle data')
    return dict(n=n,k=k,r=r,e=e,arcs=arcs,cost=cost,t=t,seats=seat,
        p=np.array([x['p_r'] for x in req]),d=np.array([x['d_r'] for x in req]),P=data['parameters'],
        nv=3*e*k+2*n*k+r*(e*k+n+2*k+n*k*(k-1)),nr=3*n*k+8*e*k+2*k+r*(n+2*e+2+4*k+5*n*k*(k-1)))

def fleet_reference(data,shift=0,transfer=0):
    import numpy as np
    b=fleet_layout(data);k=b['k'];used={};riders=[];times=[]
    for orig,dest in zip(b['p'].tolist(),b['d'].tolist()):
        tag=(orig,dest);first=used.get(tag,0)+shift;used[tag]=used.get(tag,0)+1
        riders.append([[i,i+1,(first+(transfer if i==2 else 0))%k+1] for i in range(orig,dest)])
        times.append([float(i-1) if orig<=i<=dest else 0. for i in range(1,5)])
    return dict(bus_routes=[[1,2,3,4] for _ in range(k)],bus_times=[[0.,1.,2.,3.] for _ in range(k)],
                bus_dwells=[[0.]*4 for _ in range(k)],passenger_legs=riders,rider_times=times)

def fleet_replay(data,packet,return_named=False):
    import numpy as np
    b=fleet_layout(data);n,k,r,e=b['n'],b['k'],b['r'],b['e'];arcs=b['arcs'];arcid={ab:i for i,ab in enumerate(arcs)}
    if not isinstance(packet,dict) or set(packet)!={'bus_routes','bus_times','bus_dwells','passenger_legs','rider_times'}:raise ValueError('Invalid physical fleet decision fields')
    tv=np.asarray(packet['bus_times'],float);u=np.asarray(packet['bus_dwells'],float);tp=np.asarray(packet['rider_times'],float)
    if tv.shape!=(k,n) or u.shape!=(k,n) or tp.shape!=(r,n) or not all(np.isfinite(x).all() for x in (tv,u,tp)):raise ValueError('Invalid time dimensions')
    routes=packet['bus_routes'];legs=packet['passenger_legs'];P=b['P'];M=P['M'];dmax=P['d_max'];T=b['t'];C=b['cost']
    if len(routes)!=k or len(legs)!=r:raise ValueError('Missing vehicle or rider')
    residuals={};named={} if return_named else None
    def ck(key,values):
        v=float(np.max(values,initial=0.));residuals[key]=max(residuals.get(key,0.),v)
    def save(label,inds,value):
        if named is not None and value!=0:named[label+'['+','.join(map(str,inds))+']']=float(value)
    def integer(q):return type(q) is int
    ck('time_domain',-tv);ck('time_domain',-tp);ck('dwell_bounds',np.maximum(-u,u-dmax));ck('depot_clock',abs(tv[:,0]));
    x=np.zeros((k,e),np.int8);z=np.zeros((k,e));dwell_edge=np.zeros_like(z);cost=0.;arows=np.zeros((k,n),int);loads=np.zeros((k,e),int);xf=np.zeros((k,n),int)
    for h,route in enumerate(routes):
        if not isinstance(route,list) or not route or any(not integer(i) or not 1<=i<=n for i in route) or len(set(route))!=len(route) or (route[0],route[-1])!=(1,4):raise ValueError('Invalid directed vehicle path')
        for i,j in zip(route,route[1:]):
            a=arcid[i,j];back=arcid[j,i];x[h,a]=1;arows[h,i-1]+=1;arows[h,j-1]+=1
            dwell_edge[h,a]=u[h,i-1];z[h,a]=z[h,back]=tv[h,j-1];cost+=P['alpha']*C[i-1,j-1]
            save('X',(i,j,h+1),1);save('S',(i,j,h+1),dwell_edge[h,a]);save('Z',(i,j,h+1),z[h,a]);save('Z',(j,i,h+1),z[h,back]);
    ck('unvisited_vehicle_clock',tv-M*arows)
    for a,(i,j) in enumerate(arcs):
        a2=arcid[j,i];active=x[:,a]+x[:,a2];s=dwell_edge[:,a];q=tv[:,i-1]+T[i-1,j-1]*x[:,a]+s
        ck('edge_clocks',np.maximum.reduce((z[:,a]-M*active,z[:,a]-q,q-(1-active)*M-z[:,a])))
        ck('edge_dwells',np.maximum.reduce((s-x[:,a]*M,s-u[:,i-1],u[:,i-1]-(1-x[:,a])*M-s)))
    for i in range(n):
        different=tv[:,i,None]-(tv[:,i]+u[:,i])[None,:];np.fill_diagonal(different,0.)
        ck('relaxed_transfer_synchrony',different-M)
    for a in range(r):
        trip=legs[a];orig=int(b['p'][a]);dest=int(b['d'][a]);row=tp[a];active=set();prev=None;path=[orig]
        if not isinstance(trip,list) or not trip:raise ValueError('Missing passenger trip')
        for leg in trip:
            if not isinstance(leg,list) or len(leg)!=3 or not all(integer(i) for i in leg):raise ValueError('Invalid rider leg')
            i,j,h=leg
            if not 1<=h<=k or path[-1]!=i or j in path or j==4:raise ValueError('Unconnected rider path, repeated node or depot arrival')
            index=arcid[i,j];h-=1;path.append(j);active.add(index);loads[h,index]+=1;save('Y',(i,j,h+1,a+1),1)
            if prev is None:
                ck('boarding_clock',abs(row[orig-1]-tv[h,orig-1]));ck('boarding_w_bounds',tv[h,orig-1]-M)
                # Each unselected W has value zero and satisfies the original W >= TV - M condition.
                ck('other_boarding_clocks',np.max(tv[:,orig-1])-M)
                save('V',(h+1,a+1),1);save('W',(h+1,a+1),tv[h,orig-1])
            elif prev!=h:
                xf[prev,i-1]+=1;xf[h,i-1]+=1;save('F',(a+1,i,prev+1,h+1),1)
                ck('chosen_transfer_synchrony',max(tv[prev,i-1]-tv[h,i-1]-u[h,i-1],tv[h,i-1]-tv[prev,i-1]-u[prev,i-1]))
            prev=h;cost+=P['theta']*C[i-1,j-1]
        if path[-1]!=dest:raise ValueError('Rider does not reach the specified destination')
        for j,(left,right) in enumerate(arcs):ck('passenger_arc_clocks',row[left-1]+T[left-1,right-1]-row[right-1]-(0 if j in active else M))
        ck('arrival_order',row[orig-1]-row[dest-1]);cost+=P['beta']*row[orig-1]
        for j,value in enumerate(row,1):save('TP',(j,a+1),value)
    ck('shared_bus_seats',loads-x*b['seats'][:,None]);ck('dwell_requires_transfer',u-M*xf)
    if named is not None:
        for h in range(k):
            for j in range(n):save('TV',(j+1,h+1),tv[h,j]);save('U',(j+1,h+1),u[h,j])
    return dict(method='original shared vehicle and rider flow, capacity, clocks, transfer AND conditions and synchronized dwell',variables=b['nv'],constraints=b['nr'],
                residuals=residuals,max_violation=max(residuals.values()),objective_recomputed=float(cost+P['delta']*u.sum()),peak_passenger_load=loads.max(1).tolist()),named

def fleet_check(data,candidate):
    return _check_reported_objective(candidate, _audit_fleet_check(data,candidate))


def _audit_fleet_check(data,candidate):
    import json,math
    try:
        if 'fleet_policy' in candidate:
            packet=json.loads(candidate['fleet_policy']);report,_=fleet_replay(data,packet)
        else:
            report=fleet_named_check(data,candidate.get('variables',candidate.get('decision_values')))
        report['passed']=report['max_violation']<=1e-5
        return report
    except (ValueError,KeyError,IndexError,TypeError,ArithmeticError) as exc:return dict(passed=False,error=str(exc),method='original synchronized corridor equations')


def fleet_named_check(data,values):
    import re,math
    if not isinstance(values,dict):raise ValueError('Expected a coordinate dictionary')
    b=fleet_layout(data);k,r,n=b['k'],b['r'],b['n'];roads=set(b['arcs'])
    schema={'X':(n,n,k),'S':(n,n,k),'Z':(n,n,k),'Y':(n,n,k,r),'U':(n,k),'TV':(n,k),
            'TP':(n,r),'F':(r,n,k,k),'V':(k,r),'W':(k,r)}
    routes=[{} for _ in range(k)];trips=[{} for _ in range(r)];bus_clock=[[0.]*n for _ in routes]
    dwells=[[0.]*n for _ in routes];rider_clock=[[0.]*n for _ in trips];nonzero={}
    for name,value in values.items():
        m=re.fullmatch(r'([A-Z]+)\[([1-9][0-9]*(?:,[1-9][0-9]*)*)\]',name)
        if not m or m[1] not in schema or type(value) not in (int,float) or not math.isfinite(value):raise ValueError('Invalid fleet variable '+str(name))
        family=m[1];coords=tuple(map(int,m[2].split(',')));axes=schema[family]
        if len(coords)!=len(axes) or any(i>s for i,s in zip(coords,axes)) or (family in ('X','S','Z','Y') and coords[:2] not in roads) or (family=='F' and coords[2]==coords[3]):
            raise ValueError('Unknown fleet index '+name)
        if abs(value)<1e-10:continue
        nonzero[name]=value
        if family in ('X','Y') and value>.5:
            i,j,h=coords[:3];table=routes[h-1] if family=='X' else trips[coords[3]-1]
            if i in table:raise ValueError('Branch in a single route')
            table[i]=(j,h)
        if family in ('U','TV','TP'):
            node,key=coords;({'U':dwells,'TV':bus_clock,'TP':rider_clock}[family])[key-1][node-1]=value
    def trace(tab,first):
        seq=[];at=first
        while at in tab:
            j,h=tab.pop(at);seq.append([at,j,h]);at=j
        if tab:raise ValueError('Disconnected physical arcs')
        return seq
    packet=dict(bus_routes=[[1]+[j for i,j,bus in trace(table,1)] for table in routes],
                bus_times=bus_clock,bus_dwells=dwells,passenger_legs=[trace(table,int(o)) for o,table in zip(b['p'],trips)],rider_times=rider_clock)
    report,expected=fleet_replay(data,packet,True)
    violation=max((abs(nonzero.get(q,0)-expected.get(q,0)) for q in nonzero.keys()|expected.keys()),default=0)
    report['residuals']['named_fleet_coordinates']=violation;report['max_violation']=max(report['max_violation'],violation)
    return report


def solve_adjustable_fleet(data,time_limit=3600):
    import json,math,os,time
    import gurobipy as gp
    from gurobipy import GRB
    import numpy as np
    from scipy.sparse import coo_matrix
    start=time.monotonic()
    deadline=min(start+min(3600.,float(time_limit)),float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    b=fleet_layout(data);k=b['k'];P=b['P'];C=b['cost'];T=b['t']
    if any(P[field]<0 for field in ('alpha','beta','theta','delta')):raise ValueError('Negative route or time price')
    if any(C[i-1,j-1]+1e-10<sum(C[z,z+1] for z in range(min(i,j)-1,max(i,j)-1)) or T[i-1,j-1]<abs(i-j) for i,j in b['arcs']):
        raise ValueError('Route graph lacks its adjacent-path certificate')
    packet=fleet_reference(data)
    if min(b['seats'])<9:raise ValueError('Insufficient seats for the balanced route incumbent')
    occ=[(r,l,i-1,h-1) for r,legs in enumerate(packet['passenger_legs']) for l,(i,j,h) in enumerate(legs)]
    g=len(occ);nx=g*k;end=nx+1;leg=np.array([q[2] for q in occ],dtype=np.int32);bus=np.array([q[3] for q in occ],dtype=np.int32)
    leg_cost=P['theta']*C[leg,leg+1];lower_fixed=P['alpha']*k*sum(C[i,i+1] for i in range(3))+P['beta']*float((b['p']-1).sum())
    lower=float(lower_fixed+leg_cost.sum());col=np.arange(nx,dtype=np.int32);ix=np.arange(g,dtype=np.int32)
    row=np.concatenate((np.repeat(ix,k),np.repeat(g+leg*k,k)+col%k,np.full(nx,g+2*k,np.int32),[g+2*k]))
    cols=np.r_[col,col,col,[nx]];val=np.r_[np.ones(2*nx),-np.repeat(leg_cost,k),[1.]]
    matrix=coo_matrix((val,(row,cols)),shape=(g+2*k+1,end)).tocsc()
    del row,cols,val
    env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
    model=gp.Model(env=env)
    try:
        model.Params.Threads=1;model.Params.Presolve=0;model.Params.MIPGap=0.;model.Params.MIPGapAbs=1e-7
        model.Params.TimeLimit=max(.001,deadline-time.monotonic())
        xx=model.addMVar(end,lb=np.r_[np.zeros(nx),lower-1e-8],ub=np.r_[np.ones(nx),[GRB.INFINITY]],
                         obj=np.r_[np.zeros(nx),[1.]],vtype=np.r_[np.full(nx,'B'),['C']])
        model.addMConstr(matrix,xx,np.r_[np.full(g,'='),np.full(2*k,'<'),['=']],np.r_[np.ones(g),np.tile(b['seats'],2),[lower_fixed]])
        warm=np.zeros(end);warm[ix*k+bus]=1.;warm[-1]=lower;xx.Start=warm
        model.optimize()
        if not model.SolCount:raise RuntimeError('No feasible original assignment returned by the bus allocation model')
        native=xx.X;matrix=native[:-1].reshape(g,k);selected=matrix.argmax(1)
        if np.any(matrix[ix,selected]<.999):raise ArithmeticError('Nonintegral rider leg')
        for (r,l,a,h),v in zip(occ,selected):packet['passenger_legs'][r][l][2]=int(v)+1
        proof,_=fleet_replay(data,packet)
        if proof['max_violation']>1e-6 or abs(proof['objective_recomputed']-model.ObjVal)>1e-5 or abs(lower-model.ObjVal)>1e-5:
            raise ArithmeticError('Original network objective or row replay disagrees with native model')
        # Select the balanced representative among equal-cost optima to ensure reproducible capacity calibration.
        balanced=fleet_reference(data);fresh,_=fleet_replay(data,balanced)
        if fresh['max_violation']>1e-6 or abs(fresh['objective_recomputed']-model.ObjVal)>1e-5:raise AssertionError('Balanced reference violates the unfixed optimum')
        counts=dict(variables=model.NumVars,constraints=model.NumConstrs)
        meta=dict(raw_status=int(model.Status),actual_counts=counts,runtime_seconds=float(model.Runtime),native_seconds=float(model.Runtime),
                  native_objective=float(model.ObjVal),native_bound=float(model.ObjBound),source_variables=b['nv'],source_constraints=b['nr'],
                  changed_equal_cost_native_legs=int(np.count_nonzero(selected!=bus)),original_shared_leg_decisions=int(nx))
        return dict(status='optimal',objective=float(fresh['objective_recomputed']),fleet_policy=json.dumps(balanced,separators=(',',':')),
                    solver_metadata=meta,peak_passenger_load=fresh['peak_passenger_load'],best_bound=lower,mip_gap=0.,
                    total_solve_limit_seconds=3600,solver_runtime=time.monotonic()-start,validation=fresh,
                    optimality_certificate=dict(vehicle_route_and_earliest_pickup_bound=lower_fixed,rider_shortest_path_bound=float(leg_cost.sum()),
                    original_lower_bound=lower,native_assignment_recomputed=proof['objective_recomputed']))
    finally:
        model.dispose();env.dispose()
