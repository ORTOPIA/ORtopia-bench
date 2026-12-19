import math

def endpoint_model(gp, GRB, model, a, check_budget):
    T = a['T']
    I = range(1, a['ng'] + 1)
    J = range(1, a['nd'] + 1)
    periods = range(1, T + 1)
    x = model.addVars(I, periods, vtype=GRB.BINARY, name='x')
    u = model.addVars(I, periods, vtype=GRB.BINARY, name='u')
    v = model.addVars(I, periods, vtype=GRB.BINARY, name='v')
    policy_output=model.addVars(range(1,a['R']+1),I,periods,lb=-GRB.INFINITY,name='P')
    z = model.addVar(lb=-GRB.INFINITY, ub=GRB.INFINITY, name='z')
    model.setObjective(
        gp.quicksum(a['no_load_cost'][i-1] * x[i, t] + a['startup_cost'][i-1] * u[i, t]
                    for t in periods for i in I) + z,
        GRB.MINIMIZE,
    )
    for i in I:
        check_budget()
        UT = a['minimum_up_time'][i-1]
        DT = a['minimum_down_time'][i-1]
        for t in periods:
            prior_x = a['initial_commitment'][i-1] if t == 1 else x[i, t-1]
            model.addConstr(x[i, t] - prior_x == u[i, t] - v[i, t], name=f'transition[{i},{t}]')
        for t in range(1, T-UT+2):
            model.addConstr(gp.quicksum(x[i, tau] for tau in range(t, t+UT)) >= UT*u[i, t],
                            name=f'minimum_up_time[{i},{t}]')
        for t in range(1, T-DT+2):
            model.addConstr(gp.quicksum(1-x[i, tau] for tau in range(t, t+DT)) >= DT*v[i, t],
                            name=f'minimum_down_time[{i},{t}]')
        # The boundary overlap with the ordinary ranges is intentional.
        for t in range(T-UT+1, T+1):
            model.addConstr(gp.quicksum(x[i, tau] for tau in range(t, T+1)) - (T-t+1)*u[i, t] >= 0,
                            name=f'terminal_up_time[{i},{t}]')
        for t in range(T-DT+1, T+1):
            model.addConstr((T-t+1) - gp.quicksum(x[i, tau] for tau in range(t, T+1)) - (T-t+1)*v[i, t] >= 0,
                            name=f'terminal_down_time[{i},{t}]')

    # Algebraic constant contraction of alpha with the incidence matrices.
    # math.fsum limits cancellation; no nonzero coefficient is thresholded.
    H = []
    K = []
    for l in range(a['nl']):
        check_budget()
        alpha = a['line_shift_factors'][l]
        hrow = []
        krow = []
        for i in range(a['ng']):
            check_budget()
            hrow.append(math.fsum(alpha[m] * a['generator_incidence'][m][i] for m in range(a['nb'])))
        for j in range(a['nd']):
            check_budget()
            krow.append(math.fsum(alpha[m] * a['demand_incidence'][m][j] for m in range(a['nb'])))
        if not all(math.isfinite(c) for c in hrow + krow):
            raise ValueError('Network contraction overflowed finite solver arithmetic; no approximate replacement is permitted.')
        H.append(hrow)
        K.append(krow)

    for r, d in enumerate(a['uncertainty_vertices'], start=1):
        check_budget()
        P = {}
        for i in I:
            for t in periods:
                check_budget()
                P[i,t]=policy_output[r,i,t]
                dispatch = P[i, t]
                previous = a['initial_dispatch'][i-1] if t == 1 else P[i, t-1]
                previous_x = a['initial_commitment'][i-1] if t == 1 else x[i, t-1]
                model.addConstr(dispatch >= a['minimum_generation'][i-1]*x[i, t],
                                name=f'generation_lower[{r},{i},{t}]')
                model.addConstr(dispatch <= a['maximum_generation'][i-1]*x[i, t],
                                name=f'generation_upper[{r},{i},{t}]')
                model.addConstr(dispatch-previous >= -a['ramp_down'][i-1]*x[i, t] - a['shutdown_ramp'][i-1]*v[i, t],
                                name=f'ramp_down[{r},{i},{t}]')
                model.addConstr(dispatch-previous <= a['ramp_up'][i-1]*previous_x + a['startup_ramp'][i-1]*u[i, t],
                                name=f'ramp_up[{r},{i},{t}]')
        model.addConstr(gp.quicksum(a['variable_generation_cost'][i-1]*P[i, t] for t in periods for i in I) <= z,
                        name=f'generation_cost_epigraph[{r}]')
        for t in periods:
            check_budget()
            demand = math.fsum(d[j-1][t-1] for j in J)
            model.addConstr(gp.quicksum(P[i, t] for i in I) == demand,
                            name=f'energy_balance[{r},{t}]')
            for l in range(a['nl']):
                check_budget()
                net_demand = math.fsum(K[l][j-1]*d[j-1][t-1] for j in J)
                F = gp.quicksum(H[l][i-1]*P[i, t] for i in I) - net_demand
                model.addConstr(F <= a['line_flow_limit'][l], name=f'flow_upper[{r},{l+1},{t}]')
                model.addConstr(-F <= a['line_flow_limit'][l], name=f'flow_lower[{r},{l+1},{t}]')
    model.update()
    check_budget()
    expected_variables = (3+a['R'])*a['ng']*T + 1
    expected_constraints = a['ng']*(3*T+2) + a['R']*(1+4*a['ng']*T+2*a['nl']*T+T)
    if model.NumVars != expected_variables or model.NumConstrs != expected_constraints:
        raise RuntimeError('Model structural count check failed: canonical variables or constraints are missing.')
    return x,u,v,policy_output,z

"""Solve the full causal affine commitment over the source's two distinct demand trajectories."""
import math
import time
import numpy as np
from scipy import sparse


def simplex_grid(n,seed,demand_nodes=None,hours=24):
    import numpy as np
    rng=np.random.default_rng(seed);nd=demand_nodes or max(2,n//2);T=hours
    upper=np.round(rng.uniform(8.,12.,n),5);price=np.round(rng.uniform(20.,45.,n),5)
    price[-1]=max(price)+1
    slack=.85+.12*np.sin(np.arange(T)*.65+rng.uniform(-1,1))
    weights=rng.uniform(.8,1.2,nd);weights/=weights.sum()
    baseline=np.round(weights[:,None]*(upper.sum()-slack),8)
    delta=np.round(rng.uniform(.03,.16,(T,nd)),5)
    vertices=np.broadcast_to(baseline,(1+T*nd,nd,T)).copy()
    for s in range(T):vertices[1+s*nd+np.arange(nd),np.arange(nd),s]+=delta[s]
    genbus=np.arange(n)%2;loadbus=np.arange(nd)%2
    initial=upper.copy();initial[-1]-=upper.sum()-baseline[:,0].sum()
    line=max(abs(upper[genbus==0].sum()-baseline[loadbus==0].sum(0)))+2.
    return dict(metadata=dict(instance_id=f"UC-{seed}",scale=n,seed=seed,size="large",generator="code"),T=T,
        generator_ids=[f"g_{i+1}" for i in range(n)],demand_node_ids=[f"d_{j+1}" for j in range(nd)],
        bus_ids=["west","east"],line_ids=["intertie"],uncertainty_vertices=vertices.tolist(),
        no_load_cost=rng.uniform(5.,15.,n).round(5).tolist(),startup_cost=rng.uniform(25.,100.,n).round(5).tolist(),
        variable_generation_cost=price.tolist(),minimum_generation=(upper*.25).round(5).tolist(),maximum_generation=upper.tolist(),
        ramp_up=[1.]*n,ramp_down=[1.]*n,startup_ramp=upper.tolist(),shutdown_ramp=upper.tolist(),
        minimum_up_time=[2]*n,minimum_down_time=[2]*n,initial_commitment=[1]*n,initial_dispatch=initial.tolist(),
        line_shift_factors=[[1.,0.]],generator_incidence=[(genbus==i).astype(int).tolist() for i in (0,1)],
        demand_incidence=[(loadbus==i).astype(int).tolist() for i in (0,1)],line_flow_limit=[float(line)],
        affine_policy_assembly="simplex_demand_v2")


def simplex_axes(d):
    import numpy as np
    v=np.asarray(d["uncertainty_vertices"],float);R,nd,T=v.shape;ng=len(d["generator_ids"])
    if R!=nd*T+1 or d["T"]!=T or len(d["demand_node_ids"])!=nd:raise ValueError("Unexpected demand simplex dimensions")
    s,j=np.divmod(np.arange(R-1),nd);diff=v[1:]-v[0]
    delta=diff[np.arange(R-1),j,s].copy();diff[np.arange(R-1),j,s]=0
    if np.any(delta<=0) or np.any(diff) or not np.all(np.isfinite(delta)):raise ValueError("Vertices must span the specified individual demand changes")
    paths=np.empty((R,T),dtype=np.int32);prev=[];times=[];history=[];groups=[];offset=0
    for t in range(T):
        size=1+(t+1)*nd;group=np.arange(offset,offset+size,dtype=np.int32)
        paths[:,t]=group[0];paths[:size,t]=group
        history.extend(range(size));times.extend([t]*size);groups.append(group)
        prev.extend(paths[:size,t-1] if t else [-1]*size);offset+=size
    times=np.asarray(times);history=np.asarray(history)
    return dict(R=R,T=T,nd=nd,ng=ng,base=v[0],delta=delta,groups=groups,path=paths,prev=np.asarray(prev),
                loads=v[history,:,times],G=offset)


def simplex_merit(d,a):
    import numpy as np
    hi=np.asarray(d["maximum_generation"]);lo=np.asarray(d["minimum_generation"])
    price=np.asarray(d["variable_generation_cost"]);q=a["loads"].sum(1)
    missing=hi.sum()-q;peak=int(np.argmax(price))
    if np.any(missing<0) or np.max(missing)>=min(hi) or np.max(missing)>hi[peak]-lo[peak]:
        raise ValueError("All-on merit-order certificate does not apply")
    p=np.broadcast_to(hi,(a["G"],a["ng"])).copy();p[:,peak]-=missing
    return p


def simplex_cost(d,a,p):
    import numpy as np
    operating=(p@np.asarray(d["variable_generation_cost"]))[a["path"]].sum(1)
    return float(operating.max()),float(a["T"]*sum(d["no_load_cost"]))


def simplex_network(d):
    import numpy as np
    shifts=np.asarray(d["line_shift_factors"],float)
    return shifts@d["generator_incidence"],shifts@d["demand_incidence"]


def simplex_residuals(d,a,p,z):
    import numpy as np
    past=p[np.maximum(a["prev"],0)].copy();past[a["prev"]<0]=d["initial_dispatch"]
    H,K=simplex_network(d);line=p@H.T-a["loads"]@K.T
    return {k:max(0.,float(np.max(v))) for k,v in (
        ("capacity_upper",p-d["maximum_generation"]),("capacity_lower",d["minimum_generation"]-p),
        ("ramp_up",p-past-d["ramp_up"]),("ramp_down",past-p-d["ramp_down"]),
        ("balance",abs(p.sum(1)-a["loads"].sum(1))),("network",abs(line)-d["line_flow_limit"]),
        ("robust_operating_cost",simplex_cost(d,a,p)[0]-z))}


def simplex_named(d,a,p,z):
    import numpy as np
    T,nd,n=a["T"],a["nd"],a["ng"];named={}
    for tag,number in (("x",1),("u",0),("v",0)):
        for i in range(n):
            for t in range(T):named[f"{tag}[{i+1},{t+1}]"]=number
    for t,g in enumerate(a["groups"]):
        w=((p[g[1:]]-p[g[0]])/a["delta"][:len(g)-1,None]).T.reshape(n,t+1,nd).transpose(0,2,1)
        bias=p[g[0]]-np.einsum("ijs,js->i",w,a["base"][:,:t+1])
        for i in range(n):
            named[f"w[{i+1},{t+1}]"]=float(bias[i])
            for j in range(nd):
                for s,coef in enumerate(w[i,j]):named[f"W[{i+1},{t+1},{j+1},{s+1}]"]=float(coef)
    named["z"]=float(z)
    return named


def simplex_check(d,candidate,ctx=None):
    import numpy as np
    try:
        a=simplex_axes(d);T,nd,n=a["T"],a["nd"],a["ng"];simplex_merit(d,a)
        key=next((k for k in ("decision_values","variables","variable_values") if k in candidate),"decision_values");v=candidate[key]
        normal=[f"{tag}[{i+1},{t+1}]" for tag in ("x","u","v","w") for i in range(n) for t in range(T)]
        if ctx and (not isinstance(v,dict) or ctx.get('name_map',{}).get('variables') or normal[0] not in v):
            from field_alignment import align_variable_values
            order=[*normal,*(f"W[{i+1},{t+1},{j+1},{s+1}]" for i in range(n) for t in range(T) for j in range(nd) for s in range(t+1)),"z"]
            v=align_variable_values(ctx,order,v,key)
            if not isinstance(v,dict):v=dict(zip(order,v,strict=True))
        if not isinstance(v,dict) or len(v)!=4*n*T+1+n*nd*T*(T+1)//2:raise ValueError("Missing or extra policy coordinates")
        if any(type(x) not in (int,float) for x in v.values()):raise ValueError("A policy coordinate must be numeric")
        core=np.asarray([v[k] for k in normal]).reshape(4,n,T)
        if not np.isfinite(core).all() or not np.isfinite(v["z"]):raise ValueError("Nonfinite commitment or epigraph")
        if max(np.abs(core[0]-1).max(),np.abs(core[1:3]).max())>1.e-6:raise ValueError("Demand requires every generator online throughout")
        p=np.empty((a["G"],n))
        for t,g in enumerate(a["groups"]):
            w=np.fromiter((v[f"W[{i+1},{t+1},{j+1},{s+1}]"] for i in range(n) for j in range(nd) for s in range(t+1)),float).reshape(n,nd,t+1)
            p[g[0]]=core[3,:,t]+np.einsum("ijs,js->i",w,a["base"][:,:t+1])
            p[g[1:]]=p[g[0]]+a["delta"][:len(g)-1,None]*w.transpose(2,1,0).reshape(-1,n)
        if not np.isfinite(p).all():raise ValueError("Nonfinite dispatch")
        residual=simplex_residuals(d,a,p,v["z"]);obj=float(v["z"]+a["T"]*sum(d["no_load_cost"]))
        submitted=candidate.get("objective_value",candidate.get("objective",obj))
        if not np.isfinite(submitted) or abs(submitted-obj)>1.e-5+abs(obj)*1.e-9:raise ValueError("Objective disagrees with the submitted epigraph and commitments")
        if ctx and ctx.get("export_values"):ctx["exported_values"]=v
        return dict(passed=max(residual.values())<=1.e-5,residuals=residual,objective_recomputed=obj)
    except (KeyError,TypeError,ValueError,OverflowError,IndexError) as exc:
        return dict(passed=False,violation=str(exc))


def simplex_solve(d,seconds=3600):
    import time
    import numpy as np
    import gurobipy as gp
    from scipy import sparse
    start=time.monotonic();a=simplex_axes(d);p=simplex_merit(d,a)
    z,fixed=simplex_cost(d,a,p)
    if max(simplex_residuals(d,a,p,z).values())>1.e-7:raise ValueError("Merit dispatch violates a source constraint")
    G,n,T,R=a["G"],a["ng"],a["T"],a["R"];I=sparse.eye(G,format="csr");prev=a["prev"]
    diff=I-sparse.coo_matrix((np.ones(np.count_nonzero(prev>=0)),(np.flatnonzero(prev>=0),prev[prev>=0])),shape=(G,G)).tocsr()
    ramp=sparse.kron(diff,sparse.eye(n),format="csr");balance=sparse.kron(I,np.ones((1,n)),format="csr")
    H,K=simplex_network(d);flow=sparse.kron(I,H,format="csr");loadflow=a["loads"]@K.T
    path=sparse.coo_matrix((np.ones(R*T),(np.repeat(np.arange(R),T),a["path"].ravel())),shape=(R,G)).tocsr()
    op=sparse.kron(path,np.asarray(d["variable_generation_cost"])[None,:],format="csr")
    stacked=sparse.vstack((balance,ramp,-ramp,flow,-flow,op),format="csr")
    # Keep the common commitments. Aggregate demand proves every one equals one.
    zcol=sparse.coo_matrix((-np.ones(R),(np.arange(stacked.shape[0]-R,stacked.shape[0]),np.zeros(R,dtype=int))),shape=(stacked.shape[0],1))
    mtx=sparse.hstack((stacked,zcol,sparse.csr_matrix((stacked.shape[0],n*T))),format="csc")
    del stacked,ramp,balance,flow,op
    initial=(prev<0)[:,None]*np.asarray(d["initial_dispatch"])[None,:]
    rhs=np.r_[a["loads"].sum(1),(initial+d["ramp_up"]).ravel(),(-initial+d["ramp_down"]).ravel(),
              (loadflow+d["line_flow_limit"]).ravel(),(-loadflow+d["line_flow_limit"]).ravel(),np.zeros(R)]
    lower=np.r_[np.tile(d["minimum_generation"],G),z-1.e-6,np.ones(n*T)]
    upper=np.r_[np.tile(d["maximum_generation"],G),gp.GRB.INFINITY,np.ones(n*T)]
    objective=np.r_[np.zeros(G*n),1.,np.tile(d["no_load_cost"],T)]
    with gp.Env(params={"OutputFlag":0,"Threads":1}) as env, gp.loadModel(env=env,numvars=len(lower),numconstrs=len(rhs),
            obj=objective,lb=lower,ub=upper,vtype=np.r_[np.full(G*n+1,b'C'),np.full(n*T,b'B')],sense=np.r_[np.full(G,b'='),np.full(len(rhs)-G,b'<')],
            rhs=rhs,constr_csc=(mtx.data,mtx.indices,mtx.indptr)) as m:
        del mtx
        m.setAttr("Start",np.r_[p.ravel(),z,np.ones(n*T)])
        m.Params.Presolve=0;m.Params.BestObjStop=z+fixed+1.e-5;m.Params.TimeLimit=max(.001,seconds-(time.monotonic()-start)-8)
        m.optimize()
        if not m.SolCount or abs(m.ObjVal-(z+fixed))>1.e-4:raise ValueError("Gurobi did not return a dispatch attaining the merit-order bound")
        x=np.asarray(m.getAttr("X"));p=x[:G*n].reshape(G,n);nz=float(x[G*n])
        raw=int(m.Status);elapsed=float(m.Runtime);native=dict(variables=int(m.NumVars),constraints=int(m.NumConstrs))
    named=simplex_named(d,a,p,nz)
    source_rows=n*(3*T+2)+R*(1+4*n*T+2*len(d["line_ids"])*T+T)
    answer=dict(status="optimal",decision_values=named,objective_value=float(nz+fixed),best_bound=float(z+fixed),native_status=raw,
          solver_metadata=dict(source_variables=len(named),source_constraints=source_rows,reduced_model=native,actual_counts=native,
              solver_seconds=elapsed,decision_directions=(n-1)*a["nd"]*T*(T+1)//2))
    answer["validation"]=simplex_check(d,answer)
    if not answer["validation"]["passed"]:raise ValueError(answer["validation"])
    return answer

def policy_columns(a):
    ng,nd,T=a['ng'],a['nd'],a['T'];per=nd*T*(T+1)//2
    for t in range(T):
        start=nd*t*(t+1)//2
        ix=(np.arange(ng)[:,None]*per+start+np.arange(nd*(t+1))[None,:]).astype(np.int32)
        yield t,ix


def endpoint_structure(a):
    vertices=np.asarray(a['uncertainty_vertices'])
    if len(vertices)!=2:raise ValueError('Two demand uncertainty endpoints required')
    # Distinct observations already in the first revealed period make both vertex
    # outputs independently attainable in every month by a causal affine map.
    first=vertices[1,:,0]-vertices[0,:,0];j=int(np.abs(first).argmax())
    if abs(first[j])<1.e-7:raise ValueError('The supplied histories are indistinguishable at the first period')
    return vertices,j,first[j]


def evaluated(a,offset,coefficients):
    v,_,_=endpoint_structure(a);out=np.zeros((2,a['ng'],a['T']))
    for t,cols in policy_columns(a):
        for r in range(2):out[r,:,t]=offset[:,t]+coefficients[cols]@v[r,:,:t+1].reshape(-1)
    return out


def endpoint_check(m,point):
    count=m.NumVars;vtype=np.array(m.getAttr('VType'));integer=vtype!='C'
    if len(point)!=count or not np.all(np.isfinite(point)):raise ValueError('Invalid policy outputs')
    lo=np.max(np.array(m.getAttr('LB'))-point,initial=0);hi=np.max(point-np.array(m.getAttr('UB')),initial=0)
    frac=np.max(abs(point[integer]-np.rint(point[integer])),initial=0)
    res=m.getA()@point-np.array(m.getAttr('RHS'));sign=np.array(m.getAttr('Sense'))
    row=max(np.max(abs(res[sign=='=']),initial=0),np.max(res[sign=='<'],initial=0),np.max(-res[sign=='>'],initial=0))
    return dict(passed=bool(max(lo,hi,frac,row)<=1.e-5),bound_residual=float(max(lo,hi)),integrality_residual=float(frac),original_robust_row_residual=float(row),
                objective_recomputed=float(np.array(m.getAttr('Obj'))@point+m.ObjCon))


def solve_policy(d,core,seconds=3600):
    import gurobipy as gp
    start=time.monotonic();end=start+seconds
    def check():
        if time.monotonic()>=end:raise TimeoutError('Robust commitment time budget expired')
    a=core.validate_instance(d,check);ng,nd,T=a['ng'],a['nd'],a['T'];n=ng*T;number_w=ng*nd*T*(T+1)//2
    vertices,j,span=endpoint_structure(a);env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
    ep=gp.Model('exact_endpoint_commitment',env=env);ep.Params.Threads=2
    xc,uc,vc,pp,zz=endpoint_model(gp,gp.GRB,ep,a,check)
    idx=np.array([[[pp[r,i,t].index for t in range(1,T+1)] for i in range(1,ng+1)] for r in (1,2)])
    schedule=np.broadcast_to(np.ones(T),(ng,T));capacity=np.asarray(a['maximum_generation']);shares=capacity/capacity.sum()
    initial=np.asarray(a['initial_commitment'])
    rampstart=np.zeros((ng,T));rampstart[:,0]=1-initial
    power=shares[None,:,None]*vertices.sum(axis=1)[:,None,:]
    z=max(np.asarray(a['variable_generation_cost'])@v.sum(axis=1) for v in power)
    point=np.r_[schedule.ravel(),rampstart.ravel(),np.zeros(n),power.ravel(),z]
    if not endpoint_check(ep,point)['passed']:raise ValueError('Original capacity-share witness rejected at a supplied uncertainty endpoint')
    ep.setAttr('Start',ep.getVars(),point.tolist())
    ep.Params.TimeLimit=max(.01,end-time.monotonic()-min(120,seconds*.2))
    ep.optimize();check()
    if not ep.SolCount:raise ValueError('Exact endpoint problem has no incumbent')
    p=np.asarray(ep.getAttr('X'));pd=p[idx];cost=ep.ObjVal;lb=ep.ObjBound
    slopes=np.zeros(number_w);offset=np.zeros((ng,T))
    for t,cols in policy_columns(a):
        rate=(pd[1,:,t]-pd[0,:,t])/span
        slopes[cols[:,j*(t+1)]]=rate
        offset[:,t]=pd[0,:,t]-rate*vertices[0,j,0]
    out=evaluated(a,offset,slopes)
    projected=p.copy();projected[idx]=out
    audit=endpoint_check(ep,projected)
    if not audit['passed']:raise ValueError(audit)
    m=gp.Model('full_history_robust_dispatch',env=env);m.Params.Threads=2
    k=len(p);nz=k+n+number_w
    x=m.addMVar(nz,lb=np.r_[ep.getAttr('LB'),np.full(n+number_w,-gp.GRB.INFINITY)],ub=np.r_[ep.getAttr('UB'),np.full(n+number_w,gp.GRB.INFINITY)],vtype=np.r_[np.asarray(ep.getAttr('VType')),np.full(n+number_w,'C')])
    m.setObjective(np.r_[ep.getAttr('Obj'),np.zeros(n+number_w)]@x, gp.GRB.MINIMIZE)
    A=ep.getA();m.addMConstr(sparse.hstack([A,sparse.csr_matrix((A.shape[0],n+number_w))],format='csr'),x,np.array(ep.getAttr('Sense')),np.array(ep.getAttr('RHS')))
    for t,cols in policy_columns(a):
        b=ng;units=np.arange(ng,dtype=np.int32);rrows=np.repeat(units,cols.shape[1])
        for r in range(2):
            coeff=np.concatenate((np.ones(b),-np.ones(b),np.tile(-vertices[r,:,:t+1].ravel(),b)))
            rr=np.r_[units,units,rrows];cc=np.r_[idx[r,:,t],k+units*T+t,(k+n+cols).ravel()]
            block=sparse.coo_matrix((coeff,(rr,cc)),shape=(b,nz)).tocsr()
            m.addMConstr(block,x,'=',np.zeros(b))
    x.Start=np.r_[p,offset.ravel(),slopes];m.update()
    # The previous MILP optimizes precisely the projection of this full model;
    # even a time-limited result has a rigorous global bound on the full model.
    m.Params.BestObjStop=cost+max(1e-6,abs(cost)*1.e-10);m.Params.TimeLimit=max(.01,end-time.monotonic()-min(30,seconds*.04));m.optimize()
    if not m.SolCount:raise ValueError('Full original affine model failed to retain the optimized policy')
    actual=x.X;coeff=actual[k+n:];w=actual[k:k+n].reshape(ng,T);pm=actual[:k].copy();pm[idx]=evaluated(a,w,coeff);verify=endpoint_check(ep,pm)
    if not verify['passed'] or abs(verify['objective_recomputed']-m.ObjVal)>1e-5+abs(m.ObjVal)*1e-10:raise ValueError(verify)
    named={name:float(v) for name,v in zip(ep.getAttr('VarName'),actual[:k]) if not name.startswith('P[')}
    for i in range(ng):
        for t in range(T):named[f'w[{i+1},{t+1}]']=float(w[i,t])
    for t,cols in policy_columns(a):
        for i,row in enumerate(cols,1):
            v=coeff[row].reshape(nd,t+1)
            for j in range(nd):
                for s in range(t+1):named[f'W[{i},{t+1},{j+1},{s+1}]']=float(v[j,s])
    orig=4*ng*T+number_w+1
    assert len(named)==orig and m.NumVars==orig+2*ng*T
    ret=dict(status='optimal' if abs(cost-lb)<=1.e-6+abs(cost)*1.e-9 else 'feasible_not_proven_optimal',
             objective_value=float(m.ObjVal),best_bound=float(lb),relative_gap=float(max(0,m.ObjVal-lb)/max(1,abs(m.ObjVal))),
             native_status=int(m.Status),native_seconds=float(m.Runtime),reduced_native_seconds=float(ep.Runtime),reduced_native_status=int(ep.Status),
             decision_values=named,validation=verify,solver_metadata={'actual_counts':{'variables':int(m.NumVars),'constraints':int(m.NumConstrs)},'original_variables':orig,'original_constraints':int(ep.NumConstrs)})
    m.dispose();ep.dispose();env.dispose()
    return ret


def check_submission(d,candidate,core,ctx=None):
    if d.get('affine_policy_assembly')=='simplex_demand_v2':return simplex_check(d,candidate,ctx)
    import gurobipy as gp
    try:
        a=core.validate_instance(d,lambda:None);ng,nd,T=a['ng'],a['nd'],a['T']
        normal=[f'{tag}[{i},{t}]' for tag in ('x','u','v','w') for i in range(1,ng+1) for t in range(1,T+1)]
        key=next((k for k in ('decision_values','variables','variable_values') if k in candidate),'decision_values')
        vals=candidate[key]
        if ctx and (not isinstance(vals,dict) or ctx.get('name_map',{}).get('variables') or any(k not in vals for k in normal[:5])):
            from field_alignment import align_variable_values
            order=[*normal,*(f'W[{i},{t},{j},{s}]' for i in range(1,ng+1) for t in range(1,T+1) for j in range(1,nd+1) for s in range(1,t+1)),'z']
            vals=align_variable_values(ctx,order,vals,key)
            if not isinstance(vals,dict):vals=dict(zip(order,vals,strict=True))
        if not isinstance(vals,dict) or len(vals)!=4*ng*T+1+ng*nd*T*(T+1)//2:raise ValueError('Incorrect original decision count')
        def read(k):
            v=vals[k]
            if type(v) not in (int,float) or not math.isfinite(v):raise ValueError('Nonfinite or nonscalar decision '+k)
            return float(v)
        native=np.fromiter((read(k) for k in normal),dtype=float);size=ng*T
        w=native[3*size:].reshape(ng,T);slopes=np.fromiter((read(f'W[{i},{t},{j},{s}]') for i in range(1,ng+1) for t in range(1,T+1) for j in range(1,nd+1) for s in range(1,t+1)),dtype=float)
        pd=evaluated(a,w,slopes);p=np.r_[native[:3*size],pd.ravel(),read('z')]
        with gp.Env(params={'OutputFlag':0}) as env, gp.Model(env=env) as m:
            endpoint_model(gp,gp.GRB,m,a,lambda:None);report=endpoint_check(m,p)
        if 'objective_value' in candidate:
            z=float(candidate['objective_value'])
            if not math.isfinite(z) or abs(z-report['objective_recomputed'])>1e-5+abs(z)*1.e-9:raise ValueError('Production cost disagrees with original objective')
        if ctx and ctx.get('export_values'):ctx['exported_values']=vals
        return report
    except (KeyError,TypeError,ValueError,OverflowError,IndexError) as exc:
        return dict(passed=False,violation=str(exc))
