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

"""Food baskets and the original complete two-origin delivery network."""

def food_expand(template, count, rng, spread):
    import copy
    if len(template["N_S"]) != 1 or len(template["N_T"]) != 1 or count < len(template["N_D"]):
        raise ValueError("This topology needs one procurement source, one hub and a nonempty delivery population per region")
    data = copy.deepcopy(template)
    for row in data["p_P"].values():
        for k in row:
            row[k] *= rng.uniform(1-spread,1+spread)
    for nutrient in data["Nutreq"]:
        data["Nutreq"][nutrient] *= rng.uniform(.80,.96)
    data["delivery_communities"] = {"count":count, "seed":rng.getrandbits(63), "tariff_classes_per_region":8,
                                    "average_people_per_site":64, "site_id_format":"community_{zero_based_index}"}
    return data


def food_axes(data):
    import numpy as np
    d=data
    one,hub=d["N_S"][0],d["N_T"][0];labels=(one,hub);areas=d["N_D"];foods=d["K"];K=len(foods)
    if len(d["N_S"])!=1 or len(d["N_T"])!=1:raise ValueError("Unsupported source or hub count")
    spec=d["delivery_communities"];n=spec["count"];npop=np.asarray([d["d_i"][i] for i in areas],int)
    if n<len(areas) or npop.min()<1:raise ValueError("Invalid regional beneficiary numbers")
    g=np.random.Generator(np.random.PCG64(spec["seed"]))
    def apportion(total,weights):
        shares=(total-len(weights))*weights/np.sum(weights);counts=1+np.floor(shares).astype(int)
        left=total-int(counts.sum())
        if left:counts[np.argsort(shares-np.floor(shares),kind="stable")[-left:]]+=1
        return counts
    byregion=apportion(n,npop)
    scale=max(1,int(np.ceil(spec["average_people_per_site"]*n/sum(npop))),int(np.ceil(max(byregion/npop))))
    selected=[];population=[];parent=[];classes=0
    for r,count in enumerate(byregion):
        buckets=min(spec["tariff_classes_per_region"],int(count))
        if buckets<1:raise ValueError("No delivery class")
        selected.append(classes+np.arange(count,dtype=np.int32)%buckets)
        population.append(apportion(scale*int(npop[r]),g.uniform(.5,1.5,count)))
        parent.extend([r]*buckets);classes+=buckets
    cls=np.concatenate(selected);population=np.concatenate(population);parent=np.asarray(parent,int)
    people=np.bincount(cls,weights=population,minlength=classes)
    if np.min(people)<=0:raise ValueError("Missing delivery service class")
    proc=np.array([d["p_P"][one][f] for f in foods])
    core=np.array([[d["p_T"][o][hub][f] for f in foods] for o in labels],float);core[0]+=proc
    shipment=np.array([[[d["p_T"][o][a][f] for f in foods] for o in labels] for a in areas],float)[parent]
    shipment[:,0]+=proc
    # Each delivery class has a separate direct/feeder tariff, plus the same
    # physical unloading cost at a site regardless of which approach it uses.
    shipment+=g.uniform(0,3,(classes,2,1))
    handling=g.uniform(.75,1.25,K);fee=g.uniform(.2,2.5,n)
    cap_per_person=np.array([[d["transport_capacity_tonnes"][o][a]/npop[i] for o in labels] for i,a in enumerate(areas)])[parent]
    req=np.array([d["Nutreq"][l] for l in d["L"]]);nut=np.array([[d["Nutval"][f][l] for f in foods] for l in d["L"]])
    groups=np.array([d["food_category"][f] if d["food_category"][f] is not None else -1 for f in foods])
    predictor=d["repair_provenance"]["learned_predictor"]
    corecap=np.array([d["transport_capacity_tonnes"][o][hub] for o in labels])*scale
    stock=np.array([d["procurement_capacity_tonnes"][one][f] for f in foods])*scale
    if len(d["hidden_layers"])!=1:raise ValueError("Expected the source's single hidden-layer trained model")
    h=d["hidden_layers"][0];neurons=d["R_hidden"][h]
    weights=np.array([[d["W_hidden"][h][j][f] for f in foods] for j in neurons]);bias=np.array([d["b_hidden"][h][j] for j in neurons])
    return dict(d=d,K=K,H=len(neurons),cls=cls,n=n,classes=classes,pop=population,people=people,scale=scale,
                fee=fee,handling=handling,core=core,tariff=shipment,cap_rate=cap_per_person,corecap=corecap,stock=stock,
                weights=weights,bias=bias,L=np.array([d["L_hidden"][h][j] for j in neurons]),U=np.array([d["U_hidden"][h][j] for j in neurons]),
                output=np.array([d["output_weights"][j] for j in neurons]),req=req,nut=nut,groups=groups,
                upper=np.array([d["food_upper_g"][f] for f in foods]),fixed={foods.index("salt"):5.,foods.index("sugar"):20.},
                catlo=np.array(d.get("category_lower_g",predictor["category_lower_g"])),
                cathi=np.array(d.get("category_upper_g",predictor["category_upper_g"])),h=h,neurons=neurons,labels=labels)


def food_view(b,grouped):
    import numpy as np
    if grouped:
        pop=b["people"];idx=np.arange(b["classes"])
        fees=np.bincount(b["cls"],weights=b["pop"]*b["fee"],minlength=len(pop))/pop
    else:
        pop=b["pop"];idx=b["cls"];fees=b["fee"]
    return dict(pop=pop,cost=b["tariff"][idx]+fees[:,None,None]*b["handling"][None,None,:],
                cap=pop[:,None]*b["cap_rate"][idx],N=len(pop))


def food_layout(K,H,N):
    import numpy as np
    ix={};off=0
    for k,shape in [("basket",(K,)),("score",(1,)),("preactivation",(H,)),("activation",(H,)),
                    ("indicator",(H,)),("hub_flows",(2,K)),("shipments",(N,2,K))]:
        count=int(np.prod(shape));ix[k]=np.arange(off,off+count,dtype=np.int32).reshape(shape);off+=count
    return ix,off


def food_matrix(b,v,challenge=None,lower=None,fix=None):
    import numpy as np
    from scipy import sparse
    ix,nv=food_layout(b["K"],b["H"],v["N"]);x,y,s,a,z,core,ship=ix.values()
    stride=512;split=(v["N"]+stride-1)//stride;groups=np.arange(v["N"],dtype=np.int32)//stride
    subtotal=np.arange(nv,nv+split,dtype=np.int32);objvar=nv+split;off=0
    rows=[];cols=[];coef=[];rights=[];senses=[]
    def row(shape,right,sense,*pieces):
        nonlocal off
        count=int(np.prod(shape));ids=np.arange(off,off+count,dtype=np.int32).reshape(shape);off+=count
        rights.append(np.broadcast_to(right,shape).ravel());senses.append(np.full(count,sense,"S1"))
        for jj,cc,*selector in pieces:
            rr=ids[selector[0]] if selector else ids
            if rr.ndim<np.ndim(jj):rr=rr.reshape((*rr.shape,*(1 for _ in range(np.ndim(jj)-rr.ndim))))
            rr,jj,cc=np.broadcast_arrays(rr,jj,cc)
            rows.append(rr.ravel());cols.append(jj.ravel());coef.append(cc.ravel())
    H,K,N=b["H"],b["K"],v["N"];d=b["d"]
    row((H,),b["bias"],"=",(s,1),(np.broadcast_to(x,(H,K)),-b["weights"]))
    row((H,),0,">",(a,1),(s,-1));row((H,),-b["L"],"<",(a,1),(s,-1),(z,-b["L"]))
    row((H,),0,"<",(a,1),(z,-b["U"]));row((H,),0,">",(a,1))
    row((1,),d["output_bias"],"=",(y,1),(a,-b["output"]))
    # In the complete source topology the T->T self arc cancels exactly in
    # transshipment conservation; its flow, nonnegativity and capacity remain.
    unit=1./b["scale"]
    row((K,),0,"=",(core[0],-unit),(ship[:,1].T,unit))
    # Divide the demand equality by gamma. The validation replays the
    # original, unscaled gamma * flow = persons * days * basket equation.
    mass=v["pop"]*d["days"]/d["gamma"]
    row((N,K),0,"=",(ship.transpose(0,2,1),1),(x[None,:],-mass[:,None]))
    row((len(b["req"]),),b["req"],">",(np.broadcast_to(x,b["nut"].shape),b["nut"]))
    for i,fixed in b["fixed"].items():row((1,),fixed,"=",(x[i],1))
    row((1,),d["t"],">",(y,1));row((K,),b["upper"],"<",(x,1))
    for cat,(lo,hi) in enumerate(zip(b["catlo"],b["cathi"])):
        ids=x[b["groups"]==cat];row((1,),lo,">",(ids,1));row((1,),hi,"<",(ids,1))
    row((K,),b["stock"]*unit,"<",(core[0],unit),(ship[:,0].T,unit))
    row((2,),b["corecap"],"<",(core,1));row((N,2),v["cap"],"<",(ship,1))
    if challenge is None:
        row((split,),0,"=",(subtotal,1),(ship,-v["cost"]/10000.,groups))
        row((1,),0,"=",(objvar,1),(subtotal,-1),(core,-b["core"]/10000.))
    else:
        row((1,),0,"=",(objvar,1),(x,-b["nut"][challenge]))
    c=np.zeros(objvar+1);c[-1]=1;lb=np.zeros_like(c);ub=np.full_like(c,np.inf)
    lb[y]=-np.inf;lb[s]=b["L"];ub[s]=b["U"];ub[z]=1
    if lower is not None:lb[-1]=(float(lower)-max(1e-8,abs(lower)*1e-10))/(10000. if challenge is None else 1.)
    vt=np.full(len(c),b"C");vt[z]=b"B"
    if fix is not None:
        for k,ids in ix.items():lb[ids]=fix[k];ub[ids]=fix[k]
    A=sparse.coo_matrix((np.concatenate(coef),(np.concatenate(rows),np.concatenate(cols))),shape=(off,len(c))).tocsc()
    A.eliminate_zeros()
    return ix,A,np.concatenate(rights),np.concatenate(senses),c,lb,ub,vt,groups


def food_cost(b,v,pt):
    import numpy as np
    return float(np.sum(b["core"]*pt["hub_flows"])+np.sum(v["cost"]*pt["shipments"]))


def food_native(b,v,env,deadline,challenge=None,warm=None,lower=None,fix=False):
    import numpy as np,gurobipy as gp,time
    ix,A,rhs,sense,c,lb,ub,vt,groups=food_matrix(b,v,challenge,lower,warm if fix else None)
    with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,lb=lb,ub=ub,vtype=vt,sense=sense,rhs=rhs,constr_csc=(A.data,A.indices,A.indptr)) as m:
        del A,rhs,sense,lb,ub,vt
        if warm is not None:
            vec=np.zeros(len(c))
            for k,j in ix.items():vec[j]=warm[k]
            if challenge is None:
                vec[-groups[-1]-2:-1]=np.bincount(groups,weights=np.einsum("noc,noc->n",v["cost"],warm["shipments"]))/10000.
                vec[-1]=food_cost(b,v,warm)/10000.
            else:vec[-1]=b["nut"][challenge]@warm["basket"]
            m.setAttr("Start",vec)
            native_bound=lower/(10000. if challenge is None else 1.) if lower is not None else None
            if native_bound is not None and abs(vec[-1]-native_bound)<=1e-4*max(1,abs(vec[-1])):m.Params.Presolve=0
        m.Params.MIPGap=1e-7;m.Params.FeasibilityTol=1e-9;m.Params.IntFeasTol=1e-9
        m.Params.TimeLimit=max(0,deadline-time.monotonic()-5);m.optimize()
        if not m.SolCount:raise ValueError("No native food-basket feasible solution; status "+str(m.Status))
        result=np.array(m.getAttr("X"))
        cost_unit=10000. if challenge is None else 1.
        return {k:result[j] for k,j in ix.items()},float(m.ObjVal*cost_unit),float(m.ObjBound*cost_unit),dict(raw_status=m.Status,native_incumbents=m.SolCount,runtime_seconds=m.Runtime,peak_allocated_GB=m.MaxMemUsed,actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs,nonzeros=m.NumNZs))


def food_lift(b,p):
    import numpy as np
    group=b["cls"];return dict(p,shipments=p["shipments"][group]*(b["pop"]/b["people"][group])[:,None,None])


def food_unpack(b,sol):
    import numpy as np
    v=sol.get("decision_values",sol.get("variables"))
    if v is not None:
        d=b["d"];h=b["h"];keys=d["K"];names=b["neurons"];hub=b["labels"][1]
        a={k:np.array([v[f"{s}_{h}_{j}"] for j in names]) for k,s in (("preactivation","s"),("activation","a"),("indicator","delta"))}
        a.update(basket=np.array([v["x_"+k] for k in keys]),score=np.array([v["y"]]),
                 hub_flows=np.array([[v[f"F_{o}_{hub}_{k}"] for k in keys] for o in b["labels"]]),
                 shipments=np.array([[[v[f"F_{o}_community_{n}_{k}"] for k in keys] for o in b["labels"]] for n in range(b["n"])]))
        return a
    v=sol["food_distribution"];a={k:np.asarray(v[k],float) for k in ("basket","score","preactivation","activation","indicator","hub_flows")}
    if "community_shipments" in v:a["shipments"]=np.asarray(v["community_shipments"],float)
    else:
        a["shipments"]=np.asarray(v["class_shipments"],float)
        if a["shipments"].shape!=(b["classes"],2,b["K"]):raise ValueError("Incorrect tariff-class flow dimensions")
        a=food_lift(b,a)
    return a


def food_audit(b,v,a):
    import numpy as np
    d=b["d"];x,y,s,h,z,core,F=[a[k] for k in ("basket","score","preactivation","activation","indicator","hub_flows","shipments")]
    ix,total=food_layout(b["K"],b["H"],v["N"])
    if any(j.shape!=a[k].shape or not np.isfinite(a[k]).all() for k,j in ix.items()):raise ValueError("Invalid food decision axes or values")
    errors={};worst=0.;rows=0
    def test(label,slack,equality=False,domain=False):
        nonlocal worst,rows
        q=np.asarray(slack);err=float(np.max(abs(q) if equality else q,initial=0));worst=max(worst,err)
        if err>1e-5:errors[label]=err
        if not domain:rows+=q.size
    for k in ("basket","activation","indicator","hub_flows","shipments"):test(k+"_nonnegative",-a[k],domain=True)
    test("binary_upper",z-1,domain=True);test("integrality",z-np.rint(z),True,True);test("lower_pre",b["L"]-s,domain=True);test("upper_pre",s-b["U"],domain=True)
    test("affine",s-b["weights"]@x-b["bias"],True);test("relu_lower",s-h);test("relu_ub1",h-s+b["L"]*(1-z));test("relu_ub2",h-b["U"]*z);test("relu_nonnegative",-h)
    test("score",y-b["output"]@h-d["output_bias"],True)
    # Long double sums avoid losing low-order tons across hundreds of thousands of deliveries.
    test("hub_balance",core[0]-F[:,1].sum(0,dtype=np.longdouble),True)
    test("demand_balance",d["gamma"]*F.sum(1)-v["pop"][:,None]*d["days"]*x,True)
    test("nutrients",b["req"]-b["nut"]@x)
    for i,target in b["fixed"].items():test("fixed_food_"+str(i),x[i]-target,True)
    test("palatability",d["t"]-y);test("per_food",x-b["upper"])
    for cat in range(len(b["catlo"])):
        delivered=x[b["groups"]==cat].sum()
        test("category_min",b["catlo"][cat]-delivered);test("category_max",delivered-b["cathi"][cat])
    test("source_stock",core[0]+F[:,0].sum(0,dtype=np.longdouble)-b["stock"])
    test("hub_link_caps",core.sum(1)-b["corecap"]);test("last_mile_caps",F.sum(2)-v["cap"])
    return dict(passed=not errors,max_violation=worst,violations=errors,variables=total,constraints=rows,objective_recomputed=food_cost(b,v,a),
                method="Every original food, nutrient, directed transportation flow, real procurement/transport capacity, category, ReLU and common demand-basket equation")


def food_check(data,sol):
    import math
    b=food_axes(data);r=food_audit(b,food_view(b,False),food_unpack(b,sol));claimed=float(sol.get("objective_value",sol.get("objective")))
    if not math.isfinite(claimed):raise ValueError("Reported food-distribution cost must be finite")
    gap=abs(r["objective_recomputed"]-claimed);r["objective_error"]=gap;r["passed"]=bool(r["passed"] and gap<=1e-4)
    return r


def food_encode(b,w):
    import numpy as np
    group=b["cls"];totals=np.stack([np.bincount(group,weights=col,minlength=b["classes"]) for col in w["shipments"].reshape(b["n"],-1).T],axis=1).reshape(b["classes"],2,b["K"])
    policy={k:val.tolist() for k,val in w.items() if k!="shipments"}
    replay=food_lift(b,dict(w,shipments=totals))["shipments"]
    if np.max(abs(replay-w["shipments"]),initial=0)<1e-12:
        policy["class_shipments"]=totals.tolist()
    else:policy["community_shipments"]=w["shipments"].tolist()
    return policy


def solve_food(data,limit=3600,calibrate=False):
    import numpy as np,gurobipy as gp,os,time
    started=time.monotonic();limit=min(3600.,float(limit));deadline=min(started+limit,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    b=food_axes(data);full=food_view(b,False);agg=food_view(b,True);mem=memory_settings();audit={}
    with gp.Env(empty=True) as env:
        env.setParam("Threads",1);env.setParam("SoftMemLimit",mem["soft_mem_limit_gb"]);env.setParam("LogToConsole",0)
        if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
        env.start()
        def solve_variant(b,challenge=None):
            point,_,lower,compact=food_native(b,agg,env,deadline,challenge)
            lifted=food_lift(b,point)
            values,objective,bound,native=food_native(b,full,env,deadline,challenge,lifted,lower)
            native.update(grouped_solver=compact,grouped_bound=lower)
            if not food_audit(b,full,values)["passed"]:raise ValueError(("Invalid native delivery solution",food_audit(b,full,values)))
            return values,objective,bound,native
        if calibrate:
            witness,_,_,reference=solve_variant(b)
            amounts=b["nut"]@witness["basket"];positive=b["req"]>0
            ratios=np.divide(amounts,b["req"],out=np.full_like(amounts,np.inf),where=positive)
            idx=int(ratios.argmin());factor=float(ratios[idx])
            if not .0001<factor<1000:raise ValueError("Cannot calibrate nutrient sufficiency")
            base_req=data["Nutreq"]
            def adjust(f):
                d=dict(data,Nutreq={l:v*f for l,v in base_req.items()})
                return d,dict(b,d=d,req=np.array([d["Nutreq"][l] for l in d["L"]]))
            data,final=adjust(factor);_,loose=adjust(factor*.25)
            validation=food_audit(final,full,witness)
            if not validation["passed"]:raise ValueError(("Invalid calibrated witness",validation))
            _,_,_,locked=food_native(final,full,env,deadline,None,witness,food_cost(final,full,witness),True)
            challenger,_,_,challenger_solver=solve_variant(loose,idx)
            violation=float(final["req"][idx]-b["nut"][idx]@challenger["basket"])
            if violation<=1e-5:raise ValueError("The relaxed nutrient challenger did not violate the calibrated requirement")
            audit=dict(physical_parameter="Nutreq",objective_parameter="p_P",witness_feasible=True,perturbation_rejected=True,
                       final_factor=factor,relaxed_factor=factor*.25,selected_nutrient=data["L"][idx],signed_slack_at_witness=float(amounts[idx]-final["req"][idx]),
                       violation_of_final_row_by_relaxed_feasible_point=violation,reference_solver=reference,fixed_witness_solver=locked,
                       relaxed_challenger_solver=challenger_solver,relaxed_challenger=food_encode(loose,challenger))
            b=final
        solution,_,bound,metadata=solve_variant(b)
    metadata.update(total_solve_limit_seconds=limit,host_memory=mem)
    policy=food_encode(b,solution);envelope=dict(food_distribution=policy)
    objective=food_cost(b,full,food_unpack(b,envelope))
    envelope.update(status="optimal" if metadata["raw_status"]==2 else "feasible_not_proven_optimal",objective_value=objective,best_bound=bound,
                    mip_gap=max(0.,objective-bound)/max(1.,abs(objective)),solver_metadata=metadata)
    envelope["validation"]=food_check(data,envelope)
    if not envelope["validation"]["passed"]:raise ValueError(envelope["validation"])
    return data,envelope,audit
