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

"""One interchange serving individual passengers, with independently assigned inbound and outbound vehicles."""

def commuter_axes(data):
    import numpy as np
    p=data["instances"][0]["parameters"];req=p["passenger_requests"];n=len(req);K=p["K"];v=2*n+4
    nodes=(0,v-3,v-2,v-1);src,dst=np.asarray(p["A"],np.int32).T;A=len(src)
    arcs={(int(i),int(j)):a for a,(i,j) in enumerate(zip(src,dst))}
    if len(arcs)!=A or any((i,j) not in arcs for a,b,List in [(0,nodes[1],range(1,n+1)),(nodes[2],nodes[3],range(n+1,2*n+1))] for i in [a,*List] for j in [*List,b] if i!=j and (i,j)!=(a,b)) or A!=2*n*(n+1):raise ValueError("Expected complete original pickup and delivery arc sets")
    phys=np.r_[np.arange(v-2),v-3,0];mt=np.asarray(p["t_ij"],float)
    tt=mt[phys[src],phys[dst]];into=np.flatnonzero((dst>=1)&(dst<=2*n));out=np.flatnonzero((src>=1)&(src<=2*n))
    low=np.zeros(v);high=np.zeros(v)
    for j,x in enumerate(req):
        for a,k in ((j+1,"pickup"),(j+n+1,"delivery")):
            low[a]=x["e_i_"+k];high[a]=x["l_i_"+k]
    for x in nodes:low[x],high[x]=p["virtual_node_time_windows"][str(x)]
    q=np.r_[0,[i["q_i"] for i in req],[i["q_i"] for i in req],0,0,0]
    cost=np.asarray([[p["c_ijk"][str(k)][str(i)][str(j)] for i,j in zip(src,dst)] for k in range(K)])
    return dict(p=p,n=n,K=K,V=v,A=A,j=src,i=dst,ar=arcs,tt=tt,cost=cost,E=into,O=out,low=low,high=high,q=q,
                signed=np.where((src==nodes[0])|((src>=1)&(src<=n)),q[dst],-q[dst]),nodes=nodes,
                singleton=[int(j) for j in data["commuter_stop_population"].get("distinct_requests",[])])


def commuter_layout(b):
    import numpy as np
    n,k,v,A,m=b["n"],b["K"],b["V"],b["A"],len(b["E"]);idx={};off=0
    shapes=dict(x=(k,A),eta=(k,n),theta=(k,n),etat=(k,),thet=(k,),u=(k,v),p=(k,v),nu=(k,v),
                tau=(k,),w=(k,),z=(n,),r=(n,),ut=(2*n,),pt=(2*n,),sig=(k,m),sigp=(k,m),s=(k,A),st=(k,A),g=(k,v),dl=(k,v),d=(k,v))
    for name,shape in shapes.items():
        cnt=int(np.prod(shape));idx[name]=np.arange(off,off+cnt,dtype=np.int32).reshape(shape);off+=cnt
    return idx,off


def commuter_complete(b,a):
    import numpy as np
    s,j,e=b["j"],b["i"],b["E"];p=a["p"];u=a["u"];load=a["nu"]
    return dict(a,sig=u[:,j[e]]-a["ut"][j[e]-1],sigp=p[:,j[e]]-a["pt"][j[e]-1],
                s=load[:,s]+b["signed"]-load[:,j],st=u[:,j]+p[:,s]-u[:,s]+b["tt"]*(a["d"][:,s]-1)-p[:,j])


def commuter_point(b,routes,alternative=False):
    import numpy as np
    idx,_=commuter_layout(b);v={k:np.zeros(i.shape) for k,i in idx.items() if k not in ("sig","sigp","s","st")}
    n,K=b["n"],b["K"];low=b["low"];p=b["p"];q=b["q"];v0,v1,v2,v3=b["nodes"];o=np.full(2*n,-1,int)
    for k in range(K):
        for drop in (0,1):
            row=routes[drop][k];leg=[(v2 if drop else v0),*row,(v3 if drop else v1)]
            if not row:raise ValueError("Each vehicle needs two nonempty route legs")
            for j in row:
                if o[j-1]!=-1:raise ValueError("Repeated passenger stop")
                o[j-1]=k
            for i,j in zip(leg,leg[1:]):v["x"][k,b["ar"][i,j]]=1
    if (o<0).any():raise ValueError("An individual passenger was missed")
    for i in range(n):
        if o[i]!=o[i+n]:v["eta"][o[i],i]=1;v["theta"][o[i+n],i]=1
    v["etat"]=v["eta"].max(1);v["thet"]=v["theta"].max(1)
    v["u"][:]=low;v["p"][:]=low
    if alternative:
        # Vary legal service times and occupancies only on unvisited nodes.
        # This supplies a second complete feasible assignment for measuring
        # how many source coordinates can actually take a different value.
        for k in range(K):
            for i in range(1,2*n+1):
                if o[i-1]!=k:
                    f=(i+1)/(2*n+2)
                    v["u"][k,i]+=min(.4+f,b["high"][i]-low[i])
                    v["p"][k,i]+=2+.31*f
                    v["nu"][k,i]=f
    for k in range(K):
        prev=v0;clock=low[v0];count=0;offset=0
        for j in [*routes[0][k],v1]:
            travel=b["tt"][b["ar"][prev,j]];offset+=travel*p["gamma"]*max(0,count-p["rho"]*p["Q_k"])
            clock=max(clock+travel,low[j]);v["u"][k,j]=clock;v["p"][k,j]=clock+offset;count+=q[j];v["nu"][k,j]=count;prev=j
        v["tau"][k]=clock+p["alpha"]*v["etat"][k]+p["beta"]*(q[1:n+1]@v["eta"][k])
    for i in range(n):
        if o[i]!=o[i+n]:v["z"][i]=v["tau"][o[i]]
    for k in range(K):
        wait=max([v["tau"][k],*v["z"][v["theta"][k]>.5]])
        v["w"][k]=wait;clock=wait+p["alpha"]*v["thet"][k]+p["beta"]*(q[1:n+1]@v["theta"][k]);v["u"][k,v2]=clock
        offset=v["p"][k,v1]-v["u"][k,v1];v["p"][k,v2]=clock+offset
        count=sum(q[j] for j in routes[1][k]);v["nu"][k,v2]=count;prev=v2
        for j in [*routes[1][k],v3]:
            travel=b["tt"][b["ar"][prev,j]];offset+=travel*p["gamma"]*max(0,count-p["rho"]*p["Q_k"])
            clock=max(clock+travel,low[j]);v["u"][k,j]=clock;v["p"][k,j]=clock+offset;count-=q[j];v["nu"][k,j]=count;prev=j
    v["g"]=np.maximum(0,v["nu"]-p["rho"]*p["Q_k"]);v["dl"]=(v["nu"]<=p["rho"]*p["Q_k"]).astype(float);v["d"]=1+p["gamma"]*v["g"]
    j=np.arange(1,2*n+1);v["ut"]=v["u"][o,j];v["pt"]=v["p"][o,j];v["r"]=v["pt"][n:]-v["pt"][:n]
    return commuter_complete(b,v)


def commuter_projected_layout(b):
    import numpy as np
    k, n, v, a = b["K"], b["n"], b["V"], b["A"]
    dimensions = dict(x=(k,a), eta=(k,n), theta=(k,n), etat=(k,), thet=(k,), u=(k,v),
                      p=(k,v), nu=(k,v), tau=(k,), w=(k,), z=(n,), r=(n,),
                      ut=(2*n,), pt=(2*n,), g=(k,v), dl=(k,v), d=(k,v),
                      visit=(k,2*n), offset=(k,v))
    indices = {}
    count = 0
    for key, shape in dimensions.items():
        size = int(np.prod(shape))
        indices[key] = np.arange(count,count+size,dtype=np.int32).reshape(shape)
        count += size
    return indices, count


def commuter_copy_for_calibration(data):
    entries=list(data["instances"])
    item=dict(entries[0])
    parameters=dict(item["parameters"])
    parameters["passenger_requests"]=[dict(request) for request in parameters["passenger_requests"]]
    item["parameters"]=parameters
    entries[0]=item
    return dict(data,instances=entries)


def commuter_load_separation(b, ix, model):
    """Separate projected passenger-load and perceived-clock rows on every integer point."""
    import gurobipy as gp
    import numpy as np
    source, target = b["j"],b["i"]
    big=b["p"]["M"]
    variables=model.getVars()
    allowance=2e-7
    counts=dict(candidate_solutions=0,load_rows=0,perceived_time_rows=0)
    failures=[]
    def callback(m, where):
        if where!=gp.GRB.Callback.MIPSOL:return
        try:
            counts["candidate_solutions"]+=1
            value=np.asarray(m.cbGetSolution(variables))
            offset=value[ix["offset"]];load=value[ix["nu"]];factor=value[ix["d"]]
            max_cuts=128
            for k in range(b["K"]):
                decision=value[ix["x"][k]];relax=big*(1-decision)
                load_delta=load[k,source]+b["signed"]-load[k,target]
                clock_delta=offset[k,source]-offset[k,target]+b["tt"]*(factor[k,source]-1.)
                for family,delta in (("load_rows",load_delta),("perceived_time_rows",clock_delta)):
                    failures_here=np.flatnonzero(abs(delta)>relax+allowance)
                    if len(failures_here)>max_cuts:
                        # Active violated propagation rows get priority. The
                        # next visit still checks all inactive +/-M bounds.
                        failures_here=failures_here[np.argsort(-decision[failures_here],kind="stable")[:max_cuts]]
                    for arc in failures_here:
                        s,j=source[arc],target[arc]
                        if family=="load_rows":
                            row=variables[ix["nu"][k,s]]-variables[ix["nu"][k,j]]+float(b["signed"][arc])
                        else:
                            row=variables[ix["offset"][k,s]]-variables[ix["offset"][k,j]]+float(b["tt"][arc])*(variables[ix["d"][k,s]]-1.)
                        if delta[arc]<0:row=-row
                        m.cbLazy(row+big*variables[ix["x"][k,arc]]<=big)
                        counts[family]+=1
                        max_cuts-=1
                        if max_cuts==0:return
        except BaseException as exc:
            failures.append(repr(exc));m.terminate()
    return callback,counts,failures


def commuter_projected_run(b,env,rr,bound,deadline,limit,mem,reference):
    """Solve one projected source MILP and restore its uniquely defined arc residuals."""
    import numpy as np
    import gurobipy as gp
    import time
    a=commuter_point(b,rr)
    rep=commuter_audit(b,a,rr)
    if not rep["passed"]:raise ValueError(("Reference violates source rows",rep))
    ix,A,rhs,sense,c,lo,hi,vt=commuter_matrix(b,bound)
    a["visit"]=np.zeros(ix["visit"].shape)
    for side in rr:
        for k,route in enumerate(side):a["visit"][k,np.array(route)-1]=1
    a["offset"]=a["p"]-a["u"]
    start=np.empty(len(c))
    for name,idx in ix.items():start[idx]=a[name]
    per=(b["cost"]*a["x"]).sum(1)
    start[-b["K"]-1:-1]=per;start[-1]=per.sum()
    if start[-1]<bound-1e-5:raise ValueError("Route bound exceeds a feasible dispatch")
    del a
    with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,lb=lo,ub=hi,
          vtype=vt,sense=sense,rhs=rhs,constr_csc=(A.data,A.indices,A.indptr)) as model:
        del A,rhs,sense,c,lo,hi,vt
        model.setAttr("Start",start);del start
        callback,cuts,failures=commuter_load_separation(b,ix,model)
        model.Params.Presolve=0;model.Params.MIPGap=1e-8;model.Params.FeasibilityTol=1e-8
        model.Params.IntFeasTol=1e-8;model.Params.LazyConstraints=1
        if reference:model.Params.SolutionLimit=1
        model.Params.TimeLimit=max(0.,deadline-time.monotonic()-min(35.,max(3.,limit*.07)))
        model.optimize(callback)
        if failures:raise ValueError(("Source propagation separation failed",failures[0]))
        if not model.SolCount:raise ValueError(("No native integrated route incumbent",model.Status))
        vector=np.array(model.getAttr("X"))
        point={k:vector[j] for k,j in ix.items() if k not in ("visit","offset")}
        value=float(model.ObjVal)
        lower=max(bound,model.ObjBound) if not reference else bound
        meta=dict(raw_status=model.Status,native_incumbents=model.SolCount,
             actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs),
             runtime_seconds=model.Runtime,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=limit,
             host_memory=mem,raw_gurobi_incumbent=value,separated_source_rows=cuts,
             projection="Four arc residuals defined by original equalities are eliminated exactly. Each selected or relaxed load/perceived-time inequality is separated on every MIPSOL. The remaining original equations, including every vehicle-arc travel-time inequality, are in the native matrix.")
    try:
        legs=commuter_trace(b,point["x"])
        point=commuter_complete(b,point)
        report=commuter_audit(b,point,legs)
        if not report["passed"]:raise ValueError(("Native route violates source",report))
    except ValueError:
        point=commuter_point(b,rr);legs=rr;value=rep["objective_recomputed"]
        meta["returned_prechecked_warm_route"]=True
    return point,legs,value,lower,meta


def commuter_matrix(b,lower):
    import numpy as np
    from scipy import sparse
    ix,nv=commuter_projected_layout(b);x,eta,th,et,ht,u,pv,nu,tau,w,z,ride,ut,pt,g,dl,dist,visit,offset=ix.values()
    n,K,V,A=b["n"],b["K"],b["V"],b["A"];P=b["p"];M=P["M"];lo=b["low"];hi=b["high"]
    s,j,E,O=b["j"],b["i"],b["E"],b["O"];o1,o2,o3,o4=b["nodes"];q=b["q"];tt=b["tt"]
    rows=[];cols=[];coefs=[];rights=[];senses=[];total=0
    def row(shape,rhs,sense,*terms):
        nonlocal total
        count=int(np.prod(shape));ids=np.arange(total,total+count,dtype=np.int32).reshape(shape);total+=count
        rights.append(np.broadcast_to(rhs,shape).ravel());senses.append(np.full(count,sense,"S1"))
        for jj,coef,*where in terms:
            rr=ids[where[0]] if where else ids
            if rr.ndim<np.ndim(jj):rr=rr.reshape((*rr.shape,*(1 for _ in range(np.ndim(jj)-rr.ndim))))
            rr,jj,coef=np.broadcast_arrays(rr,jj,coef)
            rows.append(rr.ravel());cols.append(jj.ravel());coefs.append(coef.ravel())
    each=slice(None);G=(K,);GP=(K,n);GPD=(K,2*n);GA=(K,A);GE=(K,len(E));GV=(K,V)
    pp=O[s[O]<=n];dd=O[s[O]>n]
    row((2*n,),1,'=',(x[:,O].T,1,(s[O]-1,)))
    for act in (pp,dd):row(G,P["Q_k"],'<',(x[:,act],q[s[act]]))
    for selected in (s==o1,s==o3,j==o2,j==o4):row(G,1,'=',(x[:,selected],1))
    row(GPD,0,'=',(x[:,E],1,(each,j[E]-1)),(x[:,O],-1,(each,s[O]-1)))
    row(GA,tt-M,'>',(u[:,j],1),(u[:,s],-1),(x,-M))
    row(GPD,lo[1:2*n+1],'>',(u[:,1:2*n+1],1),(x[:,E],-np.maximum(0,lo[s[E]]+tt[E]-lo[j[E]]),(each,j[E]-1)))
    row(GPD,hi[1:2*n+1],'<',(u[:,1:2*n+1],1),(x[:,O],-np.maximum(0,hi[s[O]]+tt[O]-hi[j[O]]),(each,s[O]-1)))
    row(GP,0,'=',(eta,1),(th,-1),(x[:,pp],-1,(each,s[pp]-1)),(x[:,dd],1,(each,s[dd]-n-1)))
    row(GP,1,'<',(eta,1),(th,1))
    for group,status in ((eta,et),(th,ht)):
        row(G,0,'<',(group,1/M),(status,-1));row(G,0,'<',(status,1),(group,-1))
    row(G,0,'=',(tau,1),(u[:,o2],-1),(et,-P["alpha"]),(eta,-P["beta"]*q[1:n+1]))
    row(G,0,'>',(w,1),(tau,-1))
    row(G,0,'=',(u[:,o3],1),(w,-1),(ht,-P["alpha"]),(th,-P["beta"]*q[1:n+1]))
    row(GP,-M,'>',(w[:,None],1),(z,-1),(th,-M))
    row(GP,-M,'>',(z,1),(tau[:,None],-1),(eta,-M))
    for start,end in ((o1,o2),(o3,o4)):row(G,P["T_k"],'<',(u[:,end],1),(u[:,start],-1))
    row((n,),P["L"],'<',(ride,1))
    # A passenger has one incoming arc in the whole network. Thus visit
    # equals its incoming binary sum, and the link bound applies exactly
    # when the vehicle serves this passenger.
    row(GPD,0,'=',(visit,1),(x[:,E],-1,(each,j[E]-1)))
    for value,shared in ((u,ut),(pv,pt)):
        row(GPD,M,'<',(value[:,1:2*n+1],1),(shared,-1),(visit,M))
        row(GPD,-M,'>',(value[:,1:2*n+1],1),(shared,-1),(visit,-M))
    row(GV,0,'=',(offset,1),(pv,-1),(u,1))
    row(G,0,'=',(nu[:,o1],1));row(G,0,'=',(nu[:,o3],1),(x[:,dd],-q[s[dd]]))
    cutoff=P["rho"]*P["Q_k"]
    row(GV,-cutoff,'>',(g,1),(nu,-1));row(GV,-cutoff,'<',(g,1),(nu,-1),(dl,-M))
    row(GV,M,'<',(g,1),(dl,M));row(GV,1,'=',(dist,1),(g,-P["gamma"]))
    row(G,0,'=',(pv[:,o3],1),(u[:,o3],-1),(pv[:,o2],-1),(u[:,o2],1))
    row((n,),0,'=',(ride,1),(pt[n:],-1),(pt[:n],1));row(G,0,'=',(pv[:,o1],1),(u[:,o1],-1))
    # The extra per-vehicle costs carry the independently certified route
    # lower bound without modifying any original feasibility row.
    subtotals=np.arange(nv,nv+K,dtype=np.int32);objective=nv+K
    row(G,0,'=',(subtotals,1),(x,-b["cost"]));row((1,),0,'=',(objective,1),(subtotals,-1))
    lb=np.zeros(objective+1);ub=np.full(len(lb),np.inf);vt=np.full(len(lb),b'C');c=np.zeros(len(lb));c[-1]=1;lb[-1]=lower-1e-8
    for key in ("x","eta","theta","etat","thet","dl"):vt[ix[key]]=b'B';ub[ix[key]]=1
    lb[u]=lo;ub[u]=hi;ub[nu]=P["Q_k"];lb[dist]=1
    lb[offset]=-np.inf;ub[visit]=1
    mat=sparse.coo_matrix((np.concatenate(coefs),(np.concatenate(rows),np.concatenate(cols))),shape=(total,len(lb))).tocsc()
    mat.eliminate_zeros()
    return ix,mat,np.concatenate(rights),np.concatenate(senses),c,lb,ub,vt


def commuter_audit(b,a,routes):
    import numpy as np
    n,k,V=b["n"],b["K"],b["V"];s,j,E,O=b["j"],b["i"],b["E"],b["O"];p=b["p"];M=p["M"];tt=b["tt"];q=b["q"];e,l=b["low"],b["high"]
    x,eta,th,et,ht,u,pv,nu,tau,w,z,r,ut,pt,sig,sigp,sl,st,g,dl,dist=[a[k] for k in ("x","eta","theta","etat","thet","u","p","nu","tau","w","z","r","ut","pt","sig","sigp","s","st","g","dl","d")]
    o1,o2,o3,o4=b["nodes"];violations={};peak=0.;nr=0;idx,nv=commuter_layout(b)
    def test(label,val,eq=False,domain=False):
        nonlocal peak,nr
        v=np.asarray(val);err=float(np.max(abs(v) if eq else v,initial=0));peak=max(peak,err)
        if err>1e-5:violations[label]=err
        if not domain:nr+=v.size
    for key,ids in idx.items():
        if a[key].shape!=ids.shape or not np.isfinite(a[key]).all():raise ValueError("Missing, nonfinite or incorrectly dimensioned "+key)
        if key not in ("sig","sigp","s","st"):test(key+"_nonnegative",-a[key],domain=True)
    for key in ("eta","theta","etat","thet","x","dl"):
        test(key+"_binary",a[key]-np.rint(a[key]),True,True);test(key+"_upper",a[key]-1,domain=True)
    for i in ("sig","sigp","s","st"):test(i+"_range",abs(a[i])-M,domain=True)
    test("window_low",e-u,domain=True);test("window_high",u-l,domain=True);test("load_cap",nu-p["Q_k"],domain=True);test("dist_domain",1-dist,domain=True)
    inbound=np.empty((k,V));out=np.empty_like(inbound);lower=np.empty_like(inbound);upper=np.empty_like(inbound)
    for vehicle in range(k):
        inbound[vehicle]=np.bincount(j,weights=x[vehicle],minlength=V);out[vehicle]=np.bincount(s,weights=x[vehicle],minlength=V)
        lower[vehicle]=np.bincount(j,weights=x[vehicle]*np.maximum(0,e[s]+tt-e[j]),minlength=V)
        upper[vehicle]=np.bincount(s,weights=x[vehicle]*np.maximum(0,l[s]+tt-l[j]),minlength=V)
    pd=slice(1,2*n+1);pu=slice(1,n+1);de=slice(n+1,2*n+1)
    test("C1",out[:,pd].sum(0)-1,True)
    for ns in (pu,de):test("C2",out[:,ns]@q[ns]-p["Q_k"])
    test("C3_depart",out[:,[o1,o3]]-1,True);test("C3_arrive",inbound[:,[o2,o4]]-1,True);test("C3_flow",out[:,pd]-inbound[:,pd],True)
    test("C4",u[:,s]+tt-u[:,j]-M*(1-x));test("C4tL",e[pd]+lower[:,pd]-u[:,pd]);test("C4tU",u[:,pd]-l[pd]-upper[:,pd])
    test("C5a",eta-th-out[:,pu]+out[:,de],True);test("C5b",eta+th-1)
    for key,flags,whole in (("eta",eta,et),("theta",th,ht)):
        test("transfer_lower_"+key,flags.sum(1)/M-whole);test("transfer_upper_"+key,whole-flags.sum(1))
    test("C5g",tau-u[:,o2]-p["alpha"]*et-p["beta"]*(eta@q[pu]),True);test("C5h",tau-w)
    test("C5i",u[:,o3]-w-p["alpha"]*ht-p["beta"]*(th@q[pu]),True)
    test("C5j",z-M*(1-th)-w[:,None]);test("C5k",tau[:,None]-M*(1-eta)-z);test("C5l",u[:,o2]-u[:,o1]-p["T_k"]);test("C5m",u[:,o4]-u[:,o3]-p["T_k"])
    test("C6a",r-p["L"])
    for key,common,diff,values in (("C6",ut,sig,u),("C9e",pt,sigp,pv)):
        test(key+"link",common[j[E]-1]+diff-values[:,j[E]],True);test(key+"upper",diff-M*(1-x[:,E]));test(key+"lower",-diff-M*(1-x[:,E]))
    test("C7a",nu[:,o1],True);test("C7b",nu[:,o3]-out[:,de]@q[de],True)
    test("C7cd",nu[:,j]+sl-nu[:,s]-b["signed"],True);test("C7e",sl-M*(1-x));test("C7f",-sl-M*(1-x))
    excess=nu-p["rho"]*p["Q_k"]
    test("C8a",excess-g);test("C8b",g-excess-M*dl);test("C8c",g-M*(1-dl));test("C8d",dist-1-p["gamma"]*g,True)
    test("C9a",pv[:,j]+st-u[:,j]-pv[:,s]+u[:,s]-tt*(dist[:,s]-1),True)
    test("C9b",st-M*(1-x));test("C9c",-st-M*(1-x));test("C9d",pv[:,o3]-u[:,o3]-pv[:,o2]+u[:,o2],True)
    test("C9f",r-pt[n:]+pt[:n],True);test("initial_perception",pv[:,o1]-u[:,o1],True)
    # Independently trace the physically served trips. A disconnected cycle
    # between distinct passengers with the same coordinates can cost zero.
    for leg,lo,hi,first,last in ((0,1,n,o1,o2),(1,n+1,2*n,o3,o4)):
        seen=set()
        for vehicle,route in enumerate(routes[leg]):
            if not route or any(type(i) is not int or i<lo or i>hi or i in seen for i in route) or len(route)!=len(set(route)):raise ValueError("Disconnected routes or duplicate passenger")
            seen.update(route);edges=[b["ar"][i,j] for i,j in zip([first,*route],[*route,last])]
            test("selected_tour",x[vehicle,edges]-1,True,True)
        if len(seen)!=n:raise ValueError("Missing passenger")
    obj=float((x*b["cost"]).sum())
    return dict(passed=not violations,variables=nv,constraints=nr,max_violation=peak,violations=violations,objective_recomputed=obj,
                method="Every original passenger assignment, both connected routes per vehicle, interchange handling and synchronization, capacity, actual and perceived time, and all four original arc-slack families")


def commuter_expand(build,base,n,r):
    data=build(base,n,r)
    data["commuter_stop_population"]={"sampling":"Original independent uniform pickup and delivery coordinates for every passenger"}
    return data


def commuter_independent_leg(b,which):
    """Original random stops. Construct a route start and a path-cover relaxation."""
    import numpy as np
    from scipy.optimize import linear_sum_assignment
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import shortest_path
    n,K=b["n"],b["K"];start,end=b["nodes"][2*which:2*which+2]
    customers=np.arange(1+n*which,1+n*(which+1));labels=[start,*customers,end]
    lookup={old:new for new,old in enumerate(labels)}
    arc=np.flatnonzero(np.isin(b["j"],[start,*customers])&np.isin(b["i"],[*customers,end]))
    tail=np.asarray([lookup[b["j"][i]] for i in arc]);head=np.asarray([lookup[b["i"][i]] for i in arc])
    cost=np.full((K,n+2,n+2),np.inf);cost[:,tail,head]=b["cost"][:,arc]
    # Every connected vehicle path contains a distinct representative
    # passenger. The cheapest-vehicle part is a directed assignment bound;
    # the vehicle's nonnegative price increment pays both shortest paths
    # through its representative. Both remain valid after time calibration.
    cheapest=cost[0,tail,head]
    increment=b["cost"][:,arc]-cheapest
    if increment.min()<-1e-9:raise ValueError("Vehicle prices must dominate vehicle zero")
    scan=np.r_[np.arange(1,n+1),np.zeros(K,int)]
    stop=np.r_[np.arange(1,n+1),np.full(K,n+1,int)]
    cover=cost[0,scan[:,None],stop];ii,jj=linear_sum_assignment(cover)
    representatives=np.empty((K,n))
    for k in range(K):
        graph=csr_matrix((increment[k],(tail,head)),shape=(n+2,n+2))
        distances=shortest_path(graph,directed=True,method="D")
        representatives[k]=distances[0,1:n+1]+distances[1:n+1,-1]
    kk,cc=linear_sum_assignment(representatives)
    lower=float(cover[ii,jj].sum()+representatives[kk,cc].sum())
    # Build feasible nonempty paths, insert each remaining customer at its
    # least expensive position and then improve whole routes, reversals and
    # inter-vehicle relocations using the original vehicle-specific prices.
    full=np.arange(1,n+1)
    first=cost[:,0,full]+cost[:,full,-1]
    kk,cc=linear_sum_assignment(first)
    routes=[[0,int(cc[k]+1),n+1] for k in range(K)]
    available=np.ones(n+2,bool);available[[0,n+1,*list(cc+1)]]=False
    for _ in range(n-K):
        nodes=np.flatnonzero(available);choice=None
        for k,rr in enumerate(routes):
            left=np.array(rr[:-1]);right=np.array(rr[1:])
            inc=cost[k,left[:,None],nodes]+cost[k,nodes,right[:,None]]-cost[k,left,right][:,None]
            pos,one=np.unravel_index(inc.argmin(),inc.shape)
            value=(float(inc[pos,one]),k,int(pos+1),int(nodes[one]))
            if choice is None or value<choice:choice=value
        _,k,pos,one=choice;routes[k].insert(pos,one);available[one]=False
    for sweep in range(max(20,3*n)):
        oldroutes=[r[:] for r in routes]
        bestmove=None
        for k,rr in enumerate(routes):
            for a in range(1,len(rr)-2):
                for z in range(a+1,len(rr)-1):
                    # Costs are symmetric between customers in the source.
                    delta=cost[k,rr[a-1],rr[z]]+cost[k,rr[a],rr[z+1]]-cost[k,rr[a-1],rr[a]]-cost[k,rr[z],rr[z+1]]
                    if delta<-1e-8 and (bestmove is None or delta<bestmove[0]):bestmove=(delta,"reverse",k,a,z)
            if len(rr)<4:continue
            for a in range(1,len(rr)-1):
                j=rr[a];removed=cost[k,rr[a-1],rr[a+1]]-cost[k,rr[a-1],j]-cost[k,j,rr[a+1]]
                for l,dest in enumerate(routes):
                    if k==l:continue
                    left=np.array(dest[:-1]);right=np.array(dest[1:])
                    delta=removed+cost[l,left,j]+cost[l,j,right]-cost[l,left,right]
                    z=int(delta.argmin())
                    if delta[z]<-1e-8 and (bestmove is None or delta[z]<bestmove[0]):bestmove=(delta[z],"relocate",k,a,l,z+1)
        if bestmove:
            _,kind,k,a,*rest=bestmove
            if kind=="reverse":
                z=rest[0];routes[k][a:z+1]=reversed(routes[k][a:z+1])
            else:
                l,pos=rest;routes[l].insert(pos,routes[k].pop(a))
        fees=np.stack([cost[:,r[:-1],r[1:]].sum(1) for r in routes],axis=1)
        rows,ids=linear_sum_assignment(fees)
        if fees[rows,ids].sum()<np.trace(fees)-1e-8:routes=[routes[j] for j in ids]
        if oldroutes==routes:break
    return [[int(labels[i]) for i in rr[1:-1]] for rr in routes],lower


def commuter_encode(a,routes):
    import numpy as np
    keys=("eta","theta","etat","thet","u","p","nu","tau","w","z","r","ut","pt","g","dl","d")
    return dict(pickup_routes=routes[0],delivery_routes=routes[1],
                arc_auxiliaries="source_equalities",**{k:(np.rint(a[k]).astype(int) if k in ("eta","theta","etat","thet","dl") else a[k]).tolist() for k in keys})


def commuter_trace(b,x):
    import numpy as np
    routes=[]
    for first,last in (b["nodes"][:2],b["nodes"][2:]):
        legs=[]
        for k in range(b["K"]):
            row=[];seen={first};cur=first
            while cur!=last:
                take=np.flatnonzero((b["j"]==cur)&(x[k]>.5))
                if len(take)!=1:raise ValueError("Missing route successor")
                cur=int(b["i"][take[0]])
                if cur in seen:raise ValueError("Cycle on vehicle path")
                seen.add(cur)
                if cur!=last:row.append(cur)
            legs.append(row)
        routes.append(legs)
    return routes


def commuter_unpack(b,sol):
    import numpy as np
    d=sol.get("decision_values",sol.get("variables"))
    n,K,V,A=b["n"],b["K"],b["V"],b["A"]
    if d is not None:
        a={}
        for k,name in (("eta","eta"),("theta","the")):
            a[k]=np.asarray([[d[f"{name}_{i}_{q}"] for i in range(1,n+1)] for q in range(K)],float)
        for k in ("u","p","nu","g","dl","d"):
            a[k]=np.asarray([[d[f"{k}_{i}_{q}"] for i in range(V)] for q in range(K)],float)
        for k in ("tau","w","etat","thet"):a[k]=np.asarray([d[f"{k}_{j}"] for j in range(K)],float)
        for k in ("r","z","ut","pt"):a[k]=np.asarray([d[f"{k}_{j}"] for j in range(1,1+(2*n if k in ("ut","pt") else n))],float)
        arcs=list(zip(b["j"],b["i"]))
        for k in ("x","s","st","sig","sigp"):
            pairs=[arcs[i] for i in b["E"]] if k in ("sig","sigp") else arcs
            a[k]=np.asarray([[d[f"{k}_{i}_{j}_{q}"] for i,j in pairs] for q in range(K)],float)
        return a,commuter_trace(b,a["x"])
    policy=sol["transfer_plan"]
    if policy.get("arc_auxiliaries")!="source_equalities":raise ValueError("Missing exact original arc reconstruction")
    routes=[policy["pickup_routes"],policy["delivery_routes"]]
    if any(len(r)!=K for r in routes):raise ValueError("Incorrect vehicle route axis")
    a={k:np.asarray(policy[k],float) for k in ("eta","theta","etat","thet","u","p","nu","tau","w","z","r","ut","pt","g","dl","d")}
    a["x"]=np.zeros((K,A))
    for h,(first,last) in enumerate((b["nodes"][:2],b["nodes"][2:])):
        for k,row in enumerate(routes[h]):
            for i,j in zip([first,*row],[*row,last]):a["x"][k,b["ar"][i,j]]=1
    return commuter_complete(b,a),routes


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


def commuter_check(data,sol):
    return _check_reported_objective(sol, _audit_commuter_check(data,sol))


def _audit_commuter_check(data,sol):
    import math
    try:
        b=commuter_axes(data);a,rr=commuter_unpack(b,sol);report=commuter_audit(b,a,rr)
        if report["passed"] and b["n"]>=70:
            import numpy as np
            alt_routes=(commuter_independent_leg(b,0)[0],commuter_independent_leg(b,1)[0])
            alt=commuter_point(b,alt_routes,True)
            if commuter_audit(b,alt,alt_routes)["passed"]:
                report["nonconstant_variables"]=sum(int(np.count_nonzero(abs(alt[k]-a[k])>1e-6)) for k in a)
        return report
    except (KeyError,ValueError,IndexError,TypeError) as exc:
        return dict(passed=False,method="original_interchange_route_state_and_arc_equations",error=str(exc))


def commuter_probe(data,limit=3600,calibrate=None):
    import gurobipy as gp,numpy as np,os,time,copy
    begin=time.monotonic();limit=min(3600.,limit);deadline=min(begin+limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")));mem=memory_settings()
    def native(b,env,rr,bound,reference=False):
        return commuter_projected_run(b,env,rr,bound,deadline,limit,mem,reference)
    b=commuter_axes(data)
    r0,b0=commuter_independent_leg(b,0);r1,b1=commuter_independent_leg(b,1);rr=(r0,r1);bound=b0+b1
    audit={}
    with gp.Env(empty=True) as env:
        env.setParam("Threads",1);env.setParam("LogToConsole",0);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"])
        if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
        env.start()
        if calibrate is not None:
            initial,legs,reference,_,md=native(b,env,rr,bound,True)
            source_values={f"r_{i}":float(initial["r"][i-1]) for i in range(1,b["n"]+1)}
            source_values.update({f"u_{i}_{k}":float(initial["u"][k,i]) for i in range(1,2*b["n"]+1) for k in range(b["K"])})
            data=commuter_copy_for_calibration(data)
            summary=calibrate(data,{},source_values)
            b=commuter_axes(data);checked=commuter_audit(b,initial,legs)
            if not checked["passed"]:raise ValueError("Initially solved reference does not satisfy the calibrated windows")
            audit.update(reference_objective=reference,reference_solver=md,calibration=summary,witness_feasible=True,
                         transfer_plan=commuter_encode(initial,legs),validation_against_final_model=checked)
            del initial
        a,legs,obj,lower,meta=native(b,env,rr,bound)
    alternate=commuter_point(b,rr,True)
    alternate_check=commuter_audit(b,alternate,rr)
    if not alternate_check["passed"]:raise ValueError(("Alternative assignment",alternate_check))
    different={k:int(np.count_nonzero(abs(a[k]-other)>1e-6)) for k,other in alternate.items()}
    sol=dict(status="optimal" if meta["raw_status"]==2 and abs(obj-lower)<=1e-5 else "feasible_not_proven_optimal",objective_value=obj,best_bound=lower,mip_gap=max(0,obj-lower)/max(1,abs(obj)),transfer_plan=commuter_encode(a,legs),solver_metadata=meta,
             optimality_certificate=dict(route_lower_bound=bound,method=("Directed assignment on all passengers with interchangeable start/end copies prices travel at the least expensive vehicle's rate. For each vehicle the price increment along its route is at least its shortest increment through a representative passenger; a rectangular assignment chooses distinct representatives. The full two-leg routing and transfer MIP supplies any stronger global bound.")),
             nonconstant_source_coordinates=dict(two_feasible_assignments_differ=sum(different.values()),by_family=different))
    sol["validation"]=commuter_check(data,sol)
    if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
    return data,sol,audit
