"""Finite-scenario Pauli pulse control with the original Euler, CVaR and L-BFGS-B model."""
def pulse_instance(n,r):
    import numpy as np
    from scipy.linalg import expm
    if n<2:raise ValueError("At least two contiguous control intervals are required")
    pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
    strength=np.asarray([r.uniform(.65,1.3),r.uniform(.65,1.3),r.uniform(.4,.85)])
    span=r.uniform(2.8,4.2);target=np.eye(2,dtype=complex)
    for j in range(4):
        u=r.uniform(.15,.85)
        h=strength[2]*pauli[2]+u*strength[0]*pauli[0]+(1-u)*strength[1]*pauli[1]
        target=expm(-1j*span*h/4)@target
    def encode(a):return [[dict(real=float(z.real),imag=float(z.imag)) for z in row] for row in a]
    d=dict(T=n,Delta_t=span/n,alpha=.55,eta=.43,theta=r.uniform(.025,.12),p=[.25,.35,.4],completion_seed=r.getrandbits(44),
           X_init=encode(np.eye(2)),X_targ=encode(target),pulse_grid=dict(encoding="time-resolved-pauli-v1",
           scenario_offsets=[[r.uniform(-.16,.16) for k in range(3)] for s in range(3)]))
    d["H^(0)"]=encode(strength[2]*pauli[2]);d["H^(j)"]={str(j+1):encode(strength[j]*pauli[j]) for j in range(2)}
    return d,dict(control_rule="two independently bounded drives on every interval; the channel-sum penalty is soft"),dict(total_physical_duration=span)


def pulse_inputs(d):
    import numpy as np
    def mat(a):return np.array([[complex(z["real"],z["imag"]) for z in row] for row in a])
    pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])
    ids=d["H^(j)"];h=np.array([mat(ids["1"]),mat(ids["2"]),mat(d["H^(0)"])])
    strength=np.einsum("sij,sji->s",h,pauli).real/2
    if set(ids)!={"1","2"} or not np.allclose(h,strength[:,None,None]*pauli,atol=1e-13,rtol=0) or not np.allclose(mat(d["X_init"]),np.eye(2)):
        raise ValueError("Incompatible initial state or Pauli control axes")
    target=mat(d["X_targ"])
    targetq=np.r_[np.trace(target).real/2,(1j*np.einsum("sij,ji->s",pauli,target)/2).real]
    if not np.allclose(target,targetq[0]*np.eye(2)-1j*np.einsum("i,ijk->jk",targetq[1:],pauli),atol=1e-11):raise ValueError("Target gate outside the real Pauli representation")
    p=np.asarray(d["p"],float);off=np.asarray(d["pulse_grid"]["scenario_offsets"],float)
    if p.shape!=(3,) or off.shape!=(3,3) or (p<=0).any() or not np.isclose(p.sum(),1.) or not 0<d["eta"]<=1 or not 0<=d["alpha"]<=1 or d["theta"]<0 or d["Delta_t"]<=0:
        raise ValueError("Invalid scenario probabilities, risk or duration")
    return pauli,(1+off)*strength*d["Delta_t"],target,targetq,p


def pulse_product(a,b):
    import numpy as np
    x=np.empty(np.broadcast_shapes(a.shape,b.shape),float)
    x[...,0]=a[...,0]*b[...,0]-np.sum(a[...,1:]*b[...,1:],axis=-1)
    x[...,1:]=a[...,:1]*b[...,1:]+b[...,:1]*a[...,1:]+np.cross(a[...,1:],b[...,1:])
    return x


def pulse_tree(u,step):
    import numpy as np
    a=np.ones((u.shape[1],4))
    a[:,1]=u[0]*step[0];a[:,2]=u[1]*step[1];a[:,3]=step[2]
    levels=[a]
    while len(a)>1:
        m=len(a)//2;b=pulse_product(a[1:2*m:2],a[:2*m:2])
        a=np.vstack((b,a[-1:])) if len(a)%2 else b
        levels.append(a)
    return levels


def pulse_pullback(levels,adj):
    import numpy as np
    conj=np.array([1.,-1.,-1.,-1.]);a=np.asarray(adj).reshape(1,4)
    for prev in reversed(levels[:-1]):
        m=len(prev)//2;new=np.empty_like(prev)
        new[1:2*m:2]=pulse_product(a[:m],prev[:2*m:2]*conj)
        new[:2*m:2]=pulse_product(prev[1:2*m:2]*conj,a[:m])
        if len(prev)%2:new[-1]=a[-1]
        a=new
    return a


def pulse_risk(d,loss):
    import numpy as np
    p=np.asarray(d["p"]);order=np.argsort(-loss,kind="stable");left=d["eta"]-(np.cumsum(p[order])-p[order])
    weights=np.zeros(len(p));weights[order]=np.minimum(p[order],np.maximum(left,0))/d["eta"]
    active=order[np.flatnonzero(weights[order]>0)[-1]]
    tau=float(loss[active]);excess=np.maximum(loss-tau,0);risk=tau+p@excess/d["eta"]
    return tau,excess,float(risk),d["alpha"]*p+(1-d["alpha"])*weights


def pulse_eval(d,u,inputs):
    import numpy as np
    pauli,steps,target,tq,p=inputs
    trees=[pulse_tree(u,s) for s in steps];overlap=np.array([l[-1][0]@tq for l in trees]);loss=1-abs(overlap)
    tau,excess,risk,weight=pulse_risk(d,loss)
    mismatch=u.sum(axis=0)-1.;value=d["alpha"]*(p@loss)+(1-d["alpha"])*risk+d["theta"]*(mismatch@mismatch)
    grad=np.tile(2*d["theta"]*mismatch,(2,1))
    for tree,s,sgn,ws in zip(trees,steps,np.sign(overlap),weight):
        v=pulse_pullback(tree,-ws*sgn*tq)
        grad[0]+=s[0]*v[:,1];grad[1]+=s[1]*v[:,2]
    return float(value),grad.ravel(),tau,excess,loss


def pulse_pack(u):
    import numpy as np,zlib,base64
    return dict(encoding="f64-zlib",values=base64.b64encode(zlib.compress(np.asarray(u,"<f8").tobytes(),2)).decode("ascii"))


def pulse_control(d,sol):
    import numpy as np,zlib,base64
    n=d["T"];supplied=sol.get("pulse_schedule")
    if supplied is None:return np.asarray(sol["control"],float)
    if supplied["encoding"]!="f64-zlib":raise ValueError("Unknown pulse sequence encoding")
    dec=zlib.decompressobj();raw=dec.decompress(base64.b64decode(supplied["values"],validate=True),16*n+1)
    if len(raw)!=16*n or not dec.eof or dec.unconsumed_tail or dec.unused_data:raise ValueError("Incomplete pulse sequence or trailing data")
    return np.frombuffer(raw,dtype="<f8").reshape(2,n)


def pulse_check(d,sol,tol=2e-6):
    import numpy as np
    u=pulse_control(d,sol);n=d["T"]
    if u.shape!=(2,n) or not np.isfinite(u).all() or min(u.ravel())<-1e-8 or max(u.ravel())>1+1e-8:return dict(passed=False,reason="Pulse amplitude outside [0,1] or incorrect sequence dimensions")
    pauli,steps,target,_,p=pulse_inputs(d);loss=[]
    # Independently propagate ordinary complex Euler matrices, in temporal order.
    for sx,sy,sz in steps:
        mat=np.empty((n,2,2),complex)
        mat[:,0,0]=1.-1j*sz;mat[:,1,1]=1.+1j*sz;mat[:,0,1]=-1j*sx*u[0]-sy*u[1];mat[:,1,0]=-1j*sx*u[0]+sy*u[1]
        while len(mat)>1:
            k=len(mat)//2;pair=mat[1:2*k:2]@mat[:2*k:2]
            mat=np.concatenate((pair,mat[-1:])) if len(mat)%2 else pair
        loss.append(1-abs(np.trace(target.conj().T@mat[0]))/2)
    loss=np.asarray(loss);tau=float(sol["risk_threshold"]);r=np.asarray(sol["risk_excess"],float)
    if r.shape!=p.shape or not np.isfinite(r).all() or not np.isfinite(tau):return dict(passed=False,reason="Invalid submitted risk threshold or excess")
    delta=u.sum(axis=0)-1;value=float(d["alpha"]*(p@loss)+(1-d["alpha"])*(tau+p@r/d["eta"])+d["theta"]*(delta@delta))
    # Score metadata cannot repair or invalidate a CVaR constraint.
    if not np.isfinite(value) or not np.isfinite(loss).all():
        return dict(passed=False,error="Nonfinite Euler propagation")
    excess_error = max(0.,float((-r).max()),float((loss-tau-r).max()))
    claims = [sol[k] for k in ("objective_value","objective") if sol.get(k) is not None]
    valid = all(type(v) in (float,int) and np.isfinite(v) and abs(v-value)<=tol for v in claims)
    return dict(passed=bool(excess_error<=tol and valid),
                feasibility_passed=bool(excess_error<=tol),objective_verified=bool(valid),
                constraint_tolerance=tol,max_violation=excess_error,objective_recomputed=value,scenario_losses=loss.tolist(),
                variables_lower_bound=2*n+8*len(p)*n,constraints_lower_bound=8*len(p)*n,
                method="All submitted control bounds, each complex Euler product, the three scenario trace losses and CVaR epigraph were independently evaluated.")


def pulse_solve(d,limit=3600):
    import numpy as np,time,os
    from scipy.optimize import minimize,Bounds
    begin=time.monotonic();deadline=min(begin+min(3600,limit),float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC","inf")))
    n=d["T"];inputs=pulse_inputs(d);rng=np.random.default_rng(d["completion_seed"])
    best=[float("inf"),None,None,None];records=[];calls=0
    def fun(x):
        nonlocal calls
        if time.monotonic()>deadline-3 and best[1] is not None:raise TimeoutError
        value,g,tau,r,_=pulse_eval(d,x.reshape(2,n),inputs);calls+=1
        if value<best[0]:best[:]=[value,x.copy(),tau,r.copy()]
        return value,g
    for k in range(2):
        start=np.full(2*n,.5) if k==0 else rng.uniform(.15,.85,2*n)
        try:
            opt=minimize(fun,start,jac=True,method="L-BFGS-B",bounds=Bounds(np.zeros(2*n),np.ones(2*n)),options=dict(maxiter=45,ftol=1e-10))
            records.append(dict(start=k,iterations=int(opt.nit),objective=float(opt.fun),reason=str(opt.message)))
        except TimeoutError:
            records.append(dict(start=k,reason="wall-clock limit"));break
    value,x,tau,r=best;u=x.reshape(2,n)
    sol=dict(status="feasible_local_solution",global_optimality_proved=False,pulse_schedule=pulse_pack(u),objective_value=value,risk_threshold=tau,
             risk_excess=r.tolist(),solver_metadata=dict(raw_status="local_search",solver_seconds=time.monotonic()-begin,
             actual_counts=dict(variables=2*n,constraints=0),reduced_model=dict(variables=2*n,constraints=0,box_bounds=2*n),
             search="SciPy L-BFGS-B with exact Euler reverse derivatives",search_runs=records,evaluations=calls,
             source_variables=(2+8*len(d["p"]))*n+1+len(d["p"]),source_constraints=8*len(d["p"])*n+len(d["p"])))
    sol["validation"]=pulse_check(d,sol)
    if not sol["validation"]["passed"]:raise ValueError(sol["validation"])
    return sol
