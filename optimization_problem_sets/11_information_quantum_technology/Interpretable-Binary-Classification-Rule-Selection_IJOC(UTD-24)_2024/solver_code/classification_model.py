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

"""Two-clause binary classification on weighted observations, using the original MILP."""
def classification_data(rng,count):
    # The observation count and number of usable predictors are independent model axes.
    features=20
    return dict(encoding='pcg64_binary_rule_observations',observations=count,J=[str(i) for i in range(features)],K=['a','b'],M=2,
                seed=rng.getrandbits(63),label_features=rng.sample(list(range(features)),4)),dict(rule_encoding='label_features'),dict(observations=count,features=features,active_clause_count=2)

def classification_arrays(data):
    import numpy as np
    count=data['observations'];p=len(data['J']);rules=np.asarray(data['label_features']).reshape(2,2)
    if data['K']!=['a','b'] or data['M']!=2 or np.unique(rules).size!=4 or np.min(rules)<0 or np.max(rules)>=p:raise ValueError('Invalid two-clause generator')
    rng=np.random.Generator(np.random.PCG64(data['seed']));bits=rng.integers(0,2,(count,p),dtype=np.uint8)
    for i in range(4):
        bits[i,rules.ravel()]=0;bits[i,rules[i%2]]=1
        if i>=2:bits[i,rules[i%2,0]]=0
    clause=bits[:,rules].all(axis=2)
    return bits,clause.any(axis=1),rng.integers(1,10,count,dtype=np.int16),clause

def check_classifier(data,candidate,tol=1e-5):
    if data.get("feature_selection_universe"):
        try:return feature_check_arrays(data,candidate,classification_arrays(data))
        except (ValueError,TypeError,KeyError,IndexError) as exc:return dict(passed=False,error=str(exc))
    import numpy as np
    bits,good,weight,_=classification_arrays(data);count,p=bits.shape;named=candidate['decision_values'];class_ids=data['K'];js=data['J']
    if len(named)!=3*count+2*p:raise ValueError('Missing or extra entries in the classification solution')
    y=np.fromiter((named[f'y_hat_{i+1}'] for i in range(count)),dtype=float,count=count)
    s=np.asarray([[named[f's_{k}_{j}'] for j in js] for k in class_ids])
    t=np.fromiter((named[f't_{i+1}_{k}'] for i in range(count) for k in class_ids),dtype=float,count=count*2).reshape(count,2)
    residual=dict(binary=0.,positive_literal=0.,negative_clause=0.,positive_link=0.,negative_link=0.,size=0.,negative_cut=0.)
    for v in (y,s,t):
        if not np.isfinite(v).all():raise ValueError('Nonfinite binary classification decision')
        residual['binary']=max(residual['binary'],float(np.max(np.minimum(abs(v),abs(v-1)))))
    residual['size']=float(np.max(s.sum(axis=1)-data['M'],initial=0))
    for i in range(0,count,32768):
        sub=slice(i,min(i+32768,count));a,b,c=1-bits[sub],y[sub],t[sub];pos=good[sub]
        for k in range(2):
            miss=a[~pos]@s[k]
            for key,val in [('positive_literal',c[pos,k,None]+a[pos]*s[k]-1),('negative_clause',1-c[~pos,k]-miss),('negative_cut',1-b[~pos]-miss)]:
                residual[key]=max(residual[key],float(np.max(val,initial=0)))
        residual['positive_link']=max(residual['positive_link'],float(np.max((b-c.sum(axis=1))[pos],initial=0)))
        residual['negative_link']=max(residual['negative_link'],float(np.max((c.sum(axis=1)-2*b)[~pos],initial=0)))
    obj=float(weight[good]@y[good]+weight[~good]@(1-y[~good]));residual['objective']=abs(obj-float(candidate.get('objective',candidate.get('objective_value',obj))))
    rows=int(2*good.sum()*p+4*(~good).sum()+count+2)
    return dict(passed=max(residual.values())<=tol,variables=3*count+2*p,constraints=rows,residuals=residual,objective_recomputed=obj,method='all_original_weighted_DNF_rows')

def classifier_matrix(data):
    import numpy as np
    from scipy import sparse
    bits,good,weight,clause=classification_arrays(data);n,p=bits.shape;nv=3*n+2*p
    pos=np.flatnonzero(good).astype(np.int32);neg=np.flatnonzero(~good).astype(np.int32);pieces=[];senses=[];right=[]
    def rowset(cols,coefs,sense,rhs):
        mat=sparse.csr_matrix((len(rhs),nv)) if not len(rhs) else sparse.coo_matrix((np.concatenate([a.ravel() for a in coefs]),(np.concatenate([a.ravel() for a,b in cols]),np.concatenate([b.ravel() for a,b in cols]))),shape=(len(rhs),nv)).tocsr()
        pieces.append(mat);senses.append(np.full(len(rhs),sense));right.append(rhs)
    def constant(n,x):return np.full(n,x,dtype=float)
    pos_i,pos_j=np.nonzero(1-bits[pos]);pos_i=pos_i.astype(np.int32);pos_j=pos_j.astype(np.int32)
    neg_i,neg_j=np.nonzero(1-bits[neg]);neg_i=neg_i.astype(np.int32);neg_j=neg_j.astype(np.int32)
    for k in range(2):
        rp=np.arange(len(pos_i),dtype=np.int32);cnt=len(rp);ts=n+2*p+2*pos[pos_i]+k
        # If a feature is one the original row is just t<=1, already its binary upper bound.
        rowset([(rp,ts),(rp,n+k*p+pos_j)],[constant(cnt,1),constant(cnt,1)],b'<',constant(cnt,1))
        rn=np.arange(len(neg),dtype=np.int32);coef=constant(len(neg_i),1)
        for id_col in (n+2*p+2*neg+k,neg):
            rowset([(rn,id_col),(neg_i,n+k*p+neg_j)],[constant(len(neg),1),coef],b'>',constant(len(neg),1))
    for group,coef,sense in ((pos,1,b'<'),(neg,2,b'>')):
        r=np.arange(len(group),dtype=np.int32);rlen=len(r)
        rowset([(r,group),(r,n+2*p+2*group),(r,n+2*p+2*group+1)],[constant(rlen,coef),constant(rlen,-1),constant(rlen,-1)],sense,constant(rlen,0))
    rowset([(np.repeat(np.arange(2,dtype=np.int32),p),n+np.arange(2*p,dtype=np.int32))],[np.ones(2*p)],b'<',np.full(2,data['M']))
    x=np.zeros(nv);x[:n]=good;x[n+2*p:]=clause.ravel()
    for k,jj in enumerate(np.asarray(data['label_features']).reshape(2,2)):x[n+k*p+jj]=1
    obj=np.zeros(nv);obj[:n]=np.where(good,weight,-weight)
    return sparse.vstack(pieces,format='csc'),np.concatenate(senses),np.concatenate(right),obj,float(weight[~good].sum()),x,int(weight.sum())

def feature_universe_data(rng,n,p):
    if min(n,p)<4:raise ValueError("At least four observations and four binary predictors are required.")
    seed=rng.getrandbits(63);rules=rng.sample(range(p),4)
    d=dict(encoding="pcg64_binary_rule_observations",observations=n,J=[str(i) for i in range(p)],K=["a","b"],M=2,
           seed=seed,label_features=rules,
           feature_selection_universe={"count":p,"predictor_ids":"The decimal index in J identifies a distinct binary feature measured on every observation.",
                                       "data_generation":"Independent binary observations, two planted two-literal conjunctions and independent integer observation weights."})
    return d,dict(literal_indices=[rules[:2],rules[2:]]),dict(raw_binary_predictors=p,source_rule_slots=2,observations=n)


def feature_coordinates(data,candidate,bits):
    import numpy as np
    n,p=bits.shape
    if "rule_selection" in candidate:
        d=candidate["rule_selection"]
        if set(d)!={"literal_indices","predicted","clause_truth"}:raise ValueError("Incomplete rule-selection assignment")
        rules=d["literal_indices"]
        if not isinstance(rules,list) or len(rules)!=2:raise ValueError("Expected exactly two source clause slots")
        if any(not isinstance(g,list) or len(g)>data["M"] or any(type(i) is not int or i<0 or i>=p for i in g) or len(set(g))!=len(g) for g in rules):
            raise ValueError("Wrong literal count, repeated literals or out-of-range feature indices")
        y=np.asarray(d["predicted"],float);t=np.asarray(d["clause_truth"],float)
    else:
        named=candidate["decision_values"]
        if len(named)!=3*n+2*p:raise ValueError("Missing or extra indexed source decisions")
        y=np.array([named[f"y_hat_{i+1}"] for i in range(n)],float)
        t=np.array([[named[f"t_{i+1}_{k}"] for k in data["K"]] for i in range(n)],float)
        rules=[]
        for k in data["K"]:
            s=np.fromiter((named[f"s_{k}_{j}"] for j in data["J"]),float,count=p)
            if not np.isfinite(s).all() or np.min(s)<-1e-6 or np.max(s)>1+1e-6 or np.max(abs(s-np.rint(s)))>1e-6:raise ValueError("Nonbinary source feature choice")
            g=np.flatnonzero(s>.5).tolist()
            if len(g)>data["M"]:raise ValueError("The classifier exceeds its maximum literal count")
            rules.append(g)
    if y.shape!=(n,) or t.shape!=(n,2) or not np.isfinite(y).all() or not np.isfinite(t).all():
        raise ValueError("Invalid prediction or clause-truth axis")
    return rules,y,t


def feature_check_arrays(data,candidate,arrays):
    import numpy as np
    bits,positive,weight,_=arrays;n,p=bits.shape
    rules,y,t=feature_coordinates(data,candidate,bits)
    bad=max(float(np.minimum(abs(y),abs(y-1)).max()),float(np.minimum(abs(t),abs(t-1)).max()))
    missing=np.column_stack([np.sum(1-bits[:,g],axis=1) if g else np.zeros(n) for g in rules])
    # On each positive row an unselected feature contributes zero. One
    # selected missing literal prohibits the clause. The original negative
    # rows involve the total number of specifically selected missing features.
    bad=max(bad,float(np.max(t[positive]-(missing[positive]==0),initial=0)),
            float(np.max((1-t-missing)[~positive],initial=0)),float(np.max((1-y[:,None]-missing)[~positive],initial=0)),
            float(np.max((y-t.sum(1))[positive],initial=0)),float(np.max((t.sum(1)-2*y)[~positive],initial=0)))
    value=float(weight[positive]@y[positive]+weight[~positive]@(1-y[~positive]))
    report = dict(passed=bool(bad<=1e-5),max_violation=bad,objective_recomputed=value,variables=int(3*n+2*p),
                constraints=int(2*positive.sum()*p+4*(~positive).sum()+n+2),
                method="Every original positive literal, negative clause, weighted accuracy and true-prediction linkage, replayed using complete sparse literal vectors.")

    return _check_reported_objective(candidate, report)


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


def feature_signatures(data,arrays):
    import numpy as np
    bits,positive,weight,_=arrays
    n,p=bits.shape
    anchored=data["label_features"][2:]
    unused=~np.all(bits[:,anchored],axis=1)
    actual=bits[unused]
    def signatures(a):
        b=np.ascontiguousarray(np.packbits(a,axis=0).T)
        return b.view(np.dtype(("V",b.shape[1]))).ravel()
    all_distinct=int(np.unique(signatures(bits)).size)
    rows=np.ascontiguousarray(np.packbits(bits,axis=1));row_count=int(np.unique(rows.view(np.dtype(("V",rows.shape[1])))).size)
    sums=actual.sum(0);valid=(sums>0)&(sums<len(actual));valid[anchored]=False
    signatures_outside=signatures(actual)
    count=int(np.unique(signatures_outside[valid]).size)
    if row_count!=n or all_distinct!=p:raise ValueError("The sampled observation or predictor universe has a repeated measured signature")
    # Each tested model uses a different first-clause literal with one fixed
    # nonempty second clause; recompute every original row on selected examples.
    indices=np.flatnonzero(valid)
    if len(indices)<3:raise ValueError("Insufficient nonconstant distinguishable literal signatures")
    example_errors=[]
    for j in [int(indices[0]),int(indices[len(indices)//2]),int(indices[-1])]:
        rules=[[j],list(anchored)];clause=np.column_stack([bits[:,j],~unused]).astype(int);pred=clause.any(1).astype(int)
        obj=float(weight[positive]@pred[positive]+weight[~positive]@(1-pred[~positive]))
        report=feature_check_arrays(data,dict(rule_selection=dict(literal_indices=rules,predicted=pred,clause_truth=clause),
                                                objective_value=obj),arrays)
        if not report["passed"]:raise ValueError("A distinguishing literal witness is infeasible")
        example_errors.append(report["max_violation"])
    return dict(selectable_first_clause_literals=count,measured_predictors=p,distinct_measured_feature_vectors=all_distinct,
                distinct_training_observations=row_count,uncovered_observations=int(unused.sum()),fixed_second_clause=anchored,
                distinct_prediction_signatures=count,weighted_classification_examples_checked=example_errors,
                proof="Hold the second real conjunction fixed. A singleton first clause selects a measured predictor, whose unique nonconstant bit signature on observations outside the second clause is the resulting prediction on those observations. Both source clause slots are nonempty. This lower bound uses just one slot and counts a predictor only once.")


def feature_master(data,arrays):
    import numpy as np
    from scipy import sparse
    bits,good,weight,clause=arrays;n,p=bits.shape;nv=3*n+2*p
    representative=np.full(p,-1,np.int32)
    positives=np.flatnonzero(good)
    for phase in range(len(positives)):
        # Rotate the eligible first constraint across records so retained
        # source rows sample the whole set of positive training observations.
        # Other positive and negative constraints are enforced by separation.
        open_features=np.flatnonzero(representative<0)
        if not len(open_features):break
        rows=positives[(open_features+phase)%len(positives)]
        blocked=bits[rows,open_features]==0
        representative[open_features[blocked]]=rows[blocked]
    j=np.flatnonzero(representative>=0).astype(np.int32);r=np.arange(len(j),dtype=np.int32);count=len(r)
    rr=[];cc=[];vv=[]
    def term(row,col,coeff):
        row,col,coeff=np.broadcast_arrays(row,col,coeff);rr.append(row.ravel().astype(np.int32,copy=False));cc.append(col.ravel().astype(np.int32,copy=False));vv.append(coeff.ravel().astype(float,copy=False))
    for k in (0,1):
        term(k*count+r,n+k*p+j,1);term(k*count+r,n+2*p+2*representative[j]+k,1)
    link=2*count+np.arange(n,dtype=np.int32);w=-(good.astype(float))+1
    term(link,np.arange(n),1+w);term(link,n+2*p+2*np.arange(n),-1);term(link,n+2*p+2*np.arange(n)+1,-1)
    sz=2*count+n
    for k in (0,1):term(sz+k,n+k*p+np.arange(p),1)
    sense=np.r_[np.full(2*count,b"<"),np.where(good,b"<",b">"),np.full(2,b"<")]
    rhs=np.r_[np.ones(2*count),np.zeros(n),np.full(2,data["M"])]
    mat=sparse.coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(len(rhs),nv)).tocsc()
    start=np.zeros(nv);start[:n]=good;start[n+2*p:]=clause.ravel()
    for k,js in enumerate(np.asarray(data["label_features"]).reshape(2,2)):start[n+k*p+js]=1
    obj=np.zeros(nv);obj[:n]=np.where(good,weight,-weight)
    return mat,sense,rhs,obj,float(weight[~good].sum()),start


def solve_feature_universe(data):
    import os,time,numpy as np,gurobipy as gp
    start=time.monotonic();deadline=min(start+3600,float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    arrays=classification_arrays(data);bits,positive,weight,original=arrays
    n,p=bits.shape;upper=int(weight.sum());signature=feature_signatures(data,arrays)
    mat,sense,rhs,c,offset,warm=feature_master(data,arrays)
    with gp.Env(empty=True) as env:
        env.setParam("LogToConsole",0);env.setParam("Threads",1);env.setParam("SoftMemLimit",memory_settings()["soft_mem_limit_gb"])
        if os.environ.get("BENCHMARK_SOLVER_LOG"):env.setParam("LogFile",os.environ["BENCHMARK_SOLVER_LOG"])
        env.start()
        with gp.loadModel(env=env,numvars=len(c),numconstrs=len(rhs),obj=c,objcon=offset,modelsense=-1,
                    vtype=np.full(len(c),b"B"),sense=sense,rhs=rhs,constr_csc=(mat.data,mat.indices,mat.indptr)) as model:
            del mat
            model.setAttr("Start",warm);del warm
            variables=model.getVars();visited=0;added=0;callback_errors=[]
            def separate(m,where):
                nonlocal visited,added
                if where!=gp.GRB.Callback.MIPSOL:return
                try:
                    visited+=1;vec=np.asarray(m.cbGetSolution(variables));yp=vec[:n];tt=vec[n+2*p:].reshape(n,2)
                    for k in (0,1):
                        si=n+k*p;chosen=np.flatnonzero(vec[si:si+p]>.5)
                        for i in range(n):
                            missed=chosen[bits[i,chosen]==0]
                            ti=n+2*p+2*i+k
                            if positive[i]:
                                if tt[i,k]>.5 and len(missed):
                                    m.cbLazy(variables[ti]+variables[si+missed[0]]<=1);added+=1
                            elif not len(missed) and (tt[i,k]<.5 or yp[i]<.5):
                                inactive=np.flatnonzero(bits[i]==0);expr=gp.LinExpr(np.ones(len(inactive)),[variables[si+j] for j in inactive])
                                if tt[i,k]<.5:m.cbLazy(expr+variables[ti]>=1);added+=1
                                if yp[i]<.5:m.cbLazy(expr+variables[i]>=1);added+=1
                except BaseException as exc:callback_errors.append(repr(exc));m.terminate()
            model.Params.Presolve=0;model.Params.LazyConstraints=1;model.Params.Heuristics=0.
            model.Params.BestObjStop=upper-1e-7;model.Params.TimeLimit=max(0,deadline-time.monotonic()-30)
            model.optimize(separate)
            if callback_errors:raise ValueError(callback_errors)
            if not model.SolCount:raise ValueError(("No full source classifier incumbent",model.Status))
            value=float(model.ObjVal);x=np.asarray(model.getAttr("X"))
            metadata=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),
                     nonzeros=model.NumNZs,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,runtime_seconds=model.Runtime,
                     native_incumbents=model.SolCount,verified_mipsol_callbacks=visited,separated_full_source_rows=added)
    rules=[np.flatnonzero(x[n+k*p:n+(k+1)*p]>.5).tolist() for k in range(2)]
    policy=dict(literal_indices=rules,predicted=np.rint(x[:n]).astype(int).tolist(),clause_truth=np.rint(x[n+2*p:]).reshape(n,2).astype(int).tolist())
    sol=dict(status="optimal" if abs(value-upper)<=1e-6 else "feasible_not_proven_optimal",objective=value,objective_value=value,
             best_bound=upper,mip_gap=(upper-value)/max(1.,abs(value)),rule_selection=policy,solver_metadata=metadata,
             optimality_certificate=dict(upper_bound_total_observation_weight=upper,direct_decision_certificate=signature,
                method="Every observation has positive weight; correctly classifying all observations attains the global upper bound. Positive-literal and negative-clause rows omitted from the initial sparse model are separated at each integer candidate."))
    sol["validation"]=feature_check_arrays(data,sol,arrays)
    if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
    metadata["whole_solver_wall_seconds"]=time.monotonic()-start
    return sol


def solve_classifier(data):
    if data.get("feature_selection_universe"):return solve_feature_universe(data)
    import time,os
    import numpy as np
    import gurobipy as gp
    start=time.monotonic();deadline=start+3600;matrix,sense,rhs,c,offset,witness,upper=classifier_matrix(data);n=data['observations'];p=len(data['J']);nv=len(c);mem=memory_settings()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0);env.setParam('Threads',1);env.setParam('SoftMemLimit',mem['soft_mem_limit_gb'])
        if os.environ.get('BENCHMARK_SOLVER_LOG'):env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=len(rhs),obj=c,objcon=offset,modelsense=-1,sense=sense,rhs=rhs,vtype=np.full(nv,b'B'),constr_csc=(matrix.data,matrix.indices,matrix.indptr)) as model:
            del matrix
            model.setAttr('Start',model.getVars(),witness);del witness
            # A correct classification earns at most its positive observation weight.
            model.Params.BestObjStop=upper-1e-7;model.Params.TimeLimit=max(0.,deadline-time.monotonic());model.optimize()
            if not model.SolCount:raise ValueError(f'No feasible classification was returned by Gurobi {model.Status}')
            v=np.asarray(model.getAttr('X'));objective=model.ObjVal
            meta=dict(raw_status=model.Status,actual_counts=dict(variables=model.NumVars,constraints=model.NumConstrs),nonzeros=model.NumNZs,host_memory=mem,peak_allocated_GB=model.MaxMemUsed,total_solve_limit_seconds=3600,remaining_gurobi_limit=model.Params.TimeLimit,runtime_seconds=model.Runtime)
    y={str(i+1):int(round(v[i])) for i in range(n)}
    s={f'{k},{j}':int(round(v[n+ki*p+ji])) for ki,k in enumerate(data['K']) for ji,j in enumerate(data['J'])}
    t={f'{i+1},{k}':int(round(v[n+2*p+2*i+ki])) for i in range(n) for ki,k in enumerate(data['K'])}
    named={f'y_hat_{i}':u for i,u in y.items()};named.update({f's_{k.replace(",", "_")}':u for k,u in s.items()});named.update({f't_{k.replace(",", "_")}':u for k,u in t.items()})
    result=dict(status='optimal' if abs(upper-objective)<=1e-7 or meta['raw_status']==2 else 'feasible_not_proven_optimal',decision_values=named,objective=objective,best_bound=upper,solver_metadata=meta,t_nk=t,s_kj=s)
    result['\u0177_n']=y;result['validation']=check_classifier(data,result)
    if abs(upper-objective)<=1e-7 and result['validation']['passed']:result['optimality_certificate']='The checked classifier attains the sum of all nonnegative observation weights.'
    return result
