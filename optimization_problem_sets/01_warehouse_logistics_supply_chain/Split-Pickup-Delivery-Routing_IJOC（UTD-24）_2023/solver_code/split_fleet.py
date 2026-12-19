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


"""Split pickup-and-delivery fleet on one shared set of commodity demands."""
def split_data(vehicles,seed,spread=.16):
    import random,math
    r=random.Random(seed)
    nodes=list(range(8));pickup=[1,2,3];delivery=[4,5,6]
    arcs=[[i,j] for i in nodes for j in nodes if i!=j]
    capacity=r.randint(18,28)
    # Each pickup admits many simultaneous loading trips. Every vehicle competes
    # for the same positive supplies and negative deliveries in the original rows.
    lots=[r.randint(vehicles//6,vehicles//4) for _ in pickup]
    q={str(i):0. for i in nodes}
    for i,n in enumerate(lots):
        q[str(pickup[i])]=float(n*capacity)
        q[str(delivery[i])]=-float(n*capacity)
    xy=[(0,0),(-4,1),(-2,4),(1,4),(-2,-2),(2,1),(4,0),(0,0)]
    cost={str(i):{} for i in nodes};time={str(i):{} for i in nodes}
    for i,j in arcs:
        price=1+math.dist(xy[i],xy[j])
        cost[str(i)][str(j)]=round(price*r.uniform(1-spread,1+spread),6)
        time[str(i)][str(j)]=round(r.uniform(.99,1.06),6)
    return {"K":list(range(1,vehicles+1)),"V":nodes,"A":arcs,"N^+":pickup,"N^-":delivery,
            "q_i":q,"d_ij":cost,"t_ij":time,"Q":capacity*r.uniform(1.04,1.2),"T":4.25,"n'":7,
            "shared_split_fleet":"four-road-leg-regional-service-v1"}


def split_axes(data):
    import numpy as np,itertools
    nodes=data["V"];k=len(data["K"]);n=len(nodes);depot=nodes.index(0);end=nodes.index(data["n'"])
    arcs=[(nodes.index(i),nodes.index(j)) for i,j in data["A"]]
    if len(set(arcs))!=len(arcs) or any(i==j for i,j in arcs):
        raise ValueError("Expected distinct directed road segments")
    rev={a:e for e,a in enumerate(arcs)}
    a=len(arcs);p=[nodes.index(i) for i in data["N^+"]];d=[nodes.index(i) for i in data["N^-"]]
    q=np.array([data["q_i"][str(i)] for i in nodes])
    c=np.array([data["d_ij"][str(nodes[i])][str(nodes[j])] for i,j in arcs])
    tt=np.array([data["t_ij"][str(nodes[i])][str(nodes[j])] for i,j in arcs])
    if tt.min()<=0 or data["T"]>=5*tt.min() or sorted([depot,end,*p,*d])!=list(range(n)):
        raise ValueError("Four-leg route enumeration requires positive times and the supplied common time budget")
    subsets=[]
    for size in range(2,len(p+d)+1):
        for sub in itertools.combinations(p+d,size):
            axis=[i for i,(u,v) in enumerate(arcs) if u in sub and v in sub]
            if axis:subsets.append((np.array(axis),size-1))
    return dict(k=k,n=n,a=a,nodes=nodes,arcs=arcs,rev=rev,p=p,d=d,q=q,c=c,time=tt,Q=float(data["Q"]),
                T=data["T"],depot=depot,end=end,subsets=subsets)


def split_patterns(b):
    import itertools,numpy as np
    # A binary circulation of at most four distinct arcs is a 2-, 3- or
    # 4-cycle, or the union of two (possibly vertex-sharing) 2-cycles.
    cycles=[()];two=[];rev=b["rev"]
    for size in (2,3,4):
        for subset in itertools.combinations(range(b["n"]),size):
            for tail in itertools.permutations(subset[1:]):
                seq=(subset[0],*tail,subset[0]);links=list(zip(seq,seq[1:]))
                if not all(link in rev for link in links):continue
                pattern=tuple(sorted(rev[e] for e in links));cycles.append(pattern)
                if size==2:two.append(pattern)
    cycles.extend(tuple(sorted((*a,*c))) for a,c in itertools.combinations(two,2))
    valid=[]
    for pattern in sorted(set(cycles)):
        x=np.zeros(b["a"]);x[list(pattern)]=1.
        if x@b["time"]>b["T"]+1e-10:continue
        if sum(b["arcs"][i][0]==b["depot"] for i in pattern)!=sum(b["arcs"][i][1]==b["end"] for i in pattern):continue
        if any(x[inside].sum()>limit for inside,limit in b["subsets"]):continue
        valid.append((pattern,x))
    return valid


def split_aggregate(data,patterns,deadline):
    import numpy as np,gurobipy as gp,time
    b=split_axes(data);k,n,Q=b["k"],b["n"],b["Q"]
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",0);env.setParam("Threads",1);env.start()
        with gp.Model(env=env) as model:
            h=model.addVars(len(patterns),lb=0,ub=k,vtype="I")
            y=model.addVars(len(patterns),n,lb=-gp.GRB.INFINITY)
            z=model.addVars(len(patterns),n,lb=0)
            model.addConstr(h.sum()==k)
            for i in range(n):model.addConstr(y.sum("*",i)==b["q"][i])
            for j,(pattern,vector) in enumerate(patterns):
                counts=np.bincount([b["arcs"][ix][0] for ix in pattern],minlength=n)
                for i in range(n):
                    model.addConstr(z[j,i]<=Q*h[j])
                    if i in b["p"]:
                        model.addConstr(y[j,i]>=0)
                        model.addConstr(y[j,i]<=min(Q,b["q"][i])*counts[i]*h[j])
                    elif i in b["d"]:
                        model.addConstr(y[j,i]<=0)
                        model.addConstr(y[j,i]>=max(-Q,b["q"][i])*counts[i]*h[j])
                    else:model.addConstr(y[j,i]==0)
                for ix,(u,v) in enumerate(b["arcs"]):
                    if v in b["p"]:
                        model.addConstr(z[j,v]>=z[j,u]+y[j,v]+(vector[ix]-1)*(Q+1)*h[j])
                    elif v in b["d"]:
                        model.addConstr(z[j,v]<=z[j,u]+y[j,v]+(1-vector[ix])*(Q+1)*h[j])
            model.setObjective(gp.quicksum((vec@b["c"])*h[j] for j,(_,vec) in enumerate(patterns)))
            model.Params.TimeLimit=max(.01,deadline-time.monotonic()-15);model.Params.MIPGap=1e-4
            model.Params.IntFeasTol=1e-9;model.Params.FeasibilityTol=1e-8
            model.optimize()
            if not model.SolCount:raise ValueError("Aggregate split routing returned no certified full fleet witness")
            groups=[]
            for j,(p,_) in enumerate(patterns):
                count=int(round(h[j].X))
                if count:
                    groups.append(dict(count=count,arc_indices=list(p),
                         service=[y[j,i].X/count for i in range(n)],load=[z[j,i].X/count for i in range(n)]))
            return groups,float(model.ObjVal),float(model.ObjBound),dict(status=model.Status,runtime=model.Runtime,
                     variables=model.NumVars,constraints=model.NumConstrs,patterns=len(patterns))


def split_check(data,candidate):
    import numpy as np
    try:
        b=split_axes(data);k,n,a,Q=b["k"],b["n"],b["a"],b["Q"]
        groups=candidate.get("fleet_patterns")
        raw=candidate.get("decision_values",candidate.get("variables"))
        if raw is not None:
            if len(raw)!=k*(a+2*n):raise ValueError("Incomplete named fleet coordinates")
            def named():
                for label in data["K"]:
                    x=np.array([raw[f"x_{i}_{j}_{label}"] for i,j in data["A"]],float)
                    if not np.isfinite(x).all() or np.max(abs(x-np.rint(x)))>1e-6 or min(x)<-1e-6 or max(x)>1+1e-6:raise ValueError("Expected binary routes")
                    yield dict(count=1,arc_indices=np.flatnonzero(x>.5).tolist(),
                           service=[raw[f"y_{i}_{label}"] for i in data["V"]],load=[raw[f"z_{i}_{label}"] for i in data["V"]])
            groups=named()
        if groups is None:raise ValueError("Missing complete split fleet assignment")
        counts=0;total=0.;demand=np.zeros(n);violation=0.;rows=(1+n+2*(len(b["p"])+len(b["d"]))+
                sum(j in b["p"]+b["d"] for _,j in b["arcs"])+2*n+3+len(b["subsets"]))*k+n
        def bound(v):
            nonlocal violation
            value=np.asarray(v,dtype=float)
            if not np.isfinite(value).all():raise ValueError("Nonfinite fleet coordinate")
            violation=max(violation,float(value.max(initial=0)))
        for g in groups:
            count=g["count"];idx=g["arc_indices"]
            if type(count)is not int or count<=0 or any(type(i)is not int or not 0<=i<a for i in idx) or len(set(idx))!=len(idx):raise ValueError("Incorrect vehicle group or duplicate road")
            x=np.zeros(a);x[idx]=1;y=np.asarray(g["service"],float);z=np.asarray(g["load"],float)
            if y.shape!=(n,) or z.shape!=(n,):raise ValueError("Incorrect service/load axis")
            inc=np.zeros(n);out=np.zeros(n)
            for i in idx:u,v=b["arcs"][i];out[u]+=1;inc[v]+=1
            bound(abs(out-inc));bound(abs(out[b["depot"]]-inc[b["end"]]));bound(abs(y[[b["depot"],b["end"]]]))
            bound(-y[b["p"]]);bound(y[b["d"]]);bound(y[b["p"]]-np.minimum(b["q"][b["p"]],Q)*out[b["p"]])
            bound(np.maximum(b["q"][b["d"]],-Q)*out[b["d"]]-y[b["d"]]);bound(-z);bound(z-Q)
            for e,(u,v) in enumerate(b["arcs"]):
                if v in b["p"]:bound(z[u]+y[v]+(x[e]-1)*(Q+1)-z[v])
                elif v in b["d"]:bound(z[v]-z[u]-y[v]-(1-x[e])*(Q+1))
            bound(b["time"]@x-b["T"])
            for inside,maximum in b["subsets"]:bound(x[inside].sum()-maximum)
            counts+=count;demand+=count*y;total+=count*(b["c"]@x)
        bound(abs(counts-k));bound(abs(demand-b["q"]));bound(abs(total-candidate.get("objective_value",candidate.get("objective",total))))
        return dict(passed=violation<=1e-5,variables=k*(a+2*n),nonconstant_variables=k*(a+2*n-2),constraints=rows,
                    objective_recomputed=total,max_violation=violation,method="all vehicle arc, shared split demand, load propagation, service limits and every original subtour subset")
    except (KeyError,TypeError,ValueError,IndexError) as exc:
        return dict(passed=False,error=str(exc))


def split_tighten(data,groups,deadline):
    """Resolve the optimal reference's continuous loads, then freeze that witness at its capacity threshold."""
    import gurobipy as gp,time,numpy as np
    b=split_axes(data);n=b["n"]
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",0);env.setParam("Threads",1);env.start()
        with gp.Model(env=env) as model:
            cap=model.addVar(lb=0,ub=b["Q"])
            y=model.addVars(len(groups),n,lb=-gp.GRB.INFINITY)
            z=model.addVars(len(groups),n,lb=0)
            for i in range(n):
                model.addConstr(gp.quicksum(g["count"]*y[j,i] for j,g in enumerate(groups))==b["q"][i])
            for j,g in enumerate(groups):
                active=set(g["arc_indices"])
                outgoing=np.bincount([b["arcs"][e][0] for e in active],minlength=n)
                for i in range(n):
                    model.addConstr(z[j,i]<=cap)
                    if i in b["p"]:
                        model.addConstr(y[j,i]>=0);model.addConstr(y[j,i]<=b["q"][i]*outgoing[i])
                        model.addConstr(y[j,i]<=cap*outgoing[i])
                    elif i in b["d"]:
                        model.addConstr(y[j,i]<=0);model.addConstr(y[j,i]>=b["q"][i]*outgoing[i])
                        model.addConstr(y[j,i]>=-cap*outgoing[i])
                    else:model.addConstr(y[j,i]==0)
                for e,(u,v) in enumerate(b["arcs"]):
                    inactive=int(e not in active)
                    if v in b["p"]:model.addConstr(z[j,v]>=z[j,u]+y[j,v]-inactive*(cap+1))
                    elif v in b["d"]:model.addConstr(z[j,v]<=z[j,u]+y[j,v]+inactive*(cap+1))
            model.setObjective(cap);model.Params.TimeLimit=max(.01,deadline-time.monotonic()-15)
            model.Params.FeasibilityTol=1e-9;model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ValueError("Unable to calibrate the physical vehicle capacity")
            new=[]
            for j,g in enumerate(groups):
                new.append({**g,"service":[y[j,i].X for i in range(n)],"load":[z[j,i].X for i in range(n)]})
            return float(cap.X),new


def split_original_block(b):
    import numpy as np
    from scipy import sparse
    n,a,Q=b["n"],b["a"],b["Q"]
    y=np.arange(n)+a;z=y+n
    rows=[];cols=[];coeff=[];sign=[];rhs=[]
    def row(items,sense,value):
        i=len(rhs);sign.append(sense);rhs.append(value)
        for j,v in items:rows.append(i);cols.append(j);coeff.append(v)
    outgoing=[[e for e,(u,_) in enumerate(b["arcs"]) if u==i] for i in range(n)]
    incoming=[[e for e,(_,v) in enumerate(b["arcs"]) if v==i] for i in range(n)]
    row([(e,1) for e in outgoing[b["depot"]]]+[(e,-1) for e in incoming[b["end"]]],b"=",0)
    for i in range(n):row([(e,1) for e in outgoing[i]]+[(e,-1) for e in incoming[i]],b"=",0)
    for i in b["p"]:
        row([(y[i],1)]+[(e,-min(b["q"][i],Q)) for e in outgoing[i]],b"<",0)
        row([(y[i],1)],b">",0)
    for i in b["d"]:
        row([(y[i],1)]+[(e,-max(b["q"][i],-Q)) for e in outgoing[i]],b">",0)
        row([(y[i],1)],b"<",0)
    for e,(u,v) in enumerate(b["arcs"]):
        if v in b["p"]:row([(z[v],1),(z[u],-1),(y[v],-1),(e,-(Q+1))],b">",-(Q+1))
        elif v in b["d"]:row([(z[v],1),(z[u],-1),(y[v],-1),(e,Q+1)],b"<",Q+1)
    for i in range(n):
        row([(z[i],1)],b"<",Q);row([(z[i],1)],b">",0)
    row(list(enumerate(b["time"])),b"<",b["T"]);row([(y[b["depot"]],1)],b"=",0);row([(y[b["end"]],1)],b"=",0)
    for sub,limit in b["subsets"]:row([(e,1) for e in sub],b"<",limit)
    mat=sparse.coo_matrix((coeff,(rows,cols)),shape=(len(rhs),a+2*n)).tocsr();mat.eliminate_zeros()
    return mat,np.asarray(sign),np.asarray(rhs,dtype=float)


def split_native(data,groups,lower,deadline):
    import os,time,numpy as np,gurobipy as gp
    from scipy import sparse
    b=split_axes(data);k,n,a=b["k"],b["n"],b["a"];block,sense,rhs=split_original_block(b)
    width=a+2*n;nv=k*width;individual=sparse.kron(sparse.eye(k,format="csr"),block,format="csr")
    rows=np.tile(np.arange(n),k);cols=(np.arange(k)[:,None]*width+a+np.arange(n)).ravel()
    common=sparse.coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(n,nv)).tocsr()
    costs=np.tile(np.r_[b["c"],np.zeros(2*n)],k)
    leading=sparse.vstack([individual,common],format="csc")
    mat=sparse.bmat([[leading,None],[sparse.csr_matrix(costs),sparse.csc_matrix([[-1.]])]],format="csc")
    del individual,common,leading
    sense=np.r_[np.tile(sense,k),np.full(n+1,b"=")];rhs=np.r_[np.tile(rhs,k),b["q"],0.]
    base_lb=np.zeros(width);base_ub=np.r_[np.ones(a),np.full(n,gp.GRB.INFINITY),np.full(n,b["Q"])]
    base_lb[a+np.array(b["d"])]=-gp.GRB.INFINITY
    base_ub[a+np.array([b["depot"],b["end"],*b["d"]])]=0.
    lb=np.r_[np.tile(base_lb,k),lower];ub=np.r_[np.tile(base_ub,k),gp.GRB.INFINITY]
    vt=np.r_[np.tile(np.r_[np.full(a,b"B"),np.full(2*n,b"C")],k),np.array([b"C"])]
    warm=np.empty((k,width));i=0
    for g in groups:
        row=np.zeros(width);row[g["arc_indices"]]=1;row[a:a+n]=g["service"];row[a+n:]=g["load"]
        warm[i:i+g["count"]]=row;i+=g["count"]
    upper=float(warm.ravel()@costs);start=np.r_[warm.ravel(),upper]
    with gp.Env(empty=True) as env:
        env.setParam("OutputFlag",1);env.setParam("LogToConsole",0);env.setParam("Threads",1)
        if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
        env.start()
        with gp.loadModel(env=env,numvars=nv+1,numconstrs=len(rhs),obj=np.r_[np.zeros(nv),1.],lb=lb,ub=ub,
                 vtype=vt,sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat,costs,warm
            model.setAttr("Start",model.getVars(),start);del start
            model.Params.SoftMemLimit=memory_settings()["soft_mem_limit_gb"]
            model.Params.TimeLimit=max(.01,deadline-time.monotonic()-12)
            model.Params.MIPGap=1e-4;model.Params.Presolve=0;model.Params.Heuristics=0
            model.optimize()
            stats=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                     runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed,native_incumbents=model.SolCount)
            if model.SolCount:
                stats["native_objective"]=model.ObjVal
                if model.ObjVal<upper-1e-5:
                    # Return the actual improved full solution, keeping identical
                    # vehicles compressed without changing any of their coordinates.
                    from collections import Counter
                    point=np.asarray(model.getAttr("X"))[:-1].reshape(k,width)
                    counts=Counter((tuple(np.flatnonzero(row[:a]>.5).tolist()),tuple(row[a:a+n]),tuple(row[a+n:])) for row in point)
                    groups=[dict(count=c,arc_indices=list(ix),service=list(y),load=list(z)) for (ix,y,z),c in counts.items()]
                    upper=float(model.ObjVal)
            return groups,upper,stats


def split_finish(data,witness,lower,reduced,begin,deadline,limit):
    import time
    lower-=1e-8*max(1.,abs(lower))
    point,obj,stats=split_native(data,witness,lower,deadline)
    final=dict(fleet_patterns=point,objective_value=obj)
    checked=split_check(data,final)
    if not checked["passed"] or lower>obj+1e-5:raise ValueError(("Invalid calibrated split fleet solution",checked))
    gap=max(0.,obj-lower)/max(1.,abs(obj))
    solution=dict(**final,status="optimal" if gap<=1e-6 else "feasible_not_proven_optimal",best_bound=lower,
               mip_gap=gap,validation=checked,solver_metadata=stats)
    stats.update(time_limit_seconds=limit,source_model_counts=dict(variables=checked["variables"],constraints=checked["constraints"]),
                 symmetry_reduction=reduced,solve_wall_seconds=time.monotonic()-begin)
    return solution


def solve_split_input(data,limit=3600):
    import os,time
    begin=time.monotonic()
    deadline=min(begin+min(limit,3600),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    patterns=split_patterns(split_axes(data))
    groups,upper,lower,reduced=split_aggregate(data,patterns,begin+.45*(deadline-begin))
    return split_finish(data,groups,lower,reduced,begin,deadline,limit)


def generate_split_fleet(vehicles,seed,spread=.16,limit=3600):
    import os,time
    begin=time.monotonic()
    deadline=min(begin+min(limit,3600),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    data=split_data(vehicles,seed,spread);base=data["Q"];b=split_axes(data);patterns=split_patterns(b)
    groups,upper,lower,reduced=split_aggregate(data,patterns,begin+.45*(deadline-begin))
    capacity,witness=split_tighten(data,groups,deadline)
    data["Q"]=min(base,capacity+1e-8)
    fixed=dict(fleet_patterns=witness,objective_value=upper)
    positive=split_check(data,fixed)
    challenge={**data,"Q":max(0.,capacity-max(1e-3,capacity*.01))}
    negative=split_check(challenge,fixed)
    if not positive["passed"] or negative["passed"]:raise ValueError(("Failed inverse witness calibration",positive,negative))
    # Feasible sets shrink monotonically as Q decreases. The looser model's
    # certified objective bound therefore remains valid on the calibrated input.
    solution=split_finish(data,witness,lower,reduced,begin,deadline,limit)
    solution["inverse_calibration"]=dict(original_Q=base,calibrated_Q=data["Q"],witness_limit=capacity,
                    challenge_Q=challenge["Q"],challenge_violation=negative["max_violation"],source_distance_spread=spread)
    return data,solution,fixed
