import numpy as np
def verify(x,p,history):
    n=x["n"];r=np.random.Generator(np.random.PCG64(x["seed"]))
    cap=r.integers(1,6,n,dtype=np.int64)
    weights=r.integers(1,301+x["offset"],n,dtype=np.int64)
    budget=int(np.sum(cap))*x["activity_fraction"]//100
    cutoff=p["witness"]["cutoff"];ties=p["witness"]["tie_units"]
    y=np.where(weights>cutoff,cap,0)
    eq=(weights==cutoff)
    y[eq]=np.minimum(cap[eq],np.maximum(0,ties-np.cumsum(cap[eq])+cap[eq]))
    # x_i=sum_{j<=i}(-1)^(i-j)y_j in the original initial-state coordinates.
    sign=np.ones(n,dtype=np.int64);sign[1::2]=-1
    state=sign*np.cumsum(sign*y)
    observed=state.copy();observed[1:]+=state[:-1]
    c=-weights.copy();c[:-1]-=weights[1:]
    primal=int(np.dot(state,c))
    dual=-int(cutoff*budget+np.dot(np.maximum(0,weights-cutoff),cap))
    ok=(np.array_equal(observed,y) and np.all(y>=0) and np.all(y<=cap) and int(y.sum())==budget
        and np.all(np.roll(cap,1)<=5*cap) and np.all(np.roll(cap,-2)<=6*cap))
    nv=n;nc=2*(n-1)+1
    good=bool(ok and cutoff>=0 and primal==dual==p["lower_bound"]==p["upper_bound"]==p["value"] and nv==x["variables"] and nc==x["constraints"])
    return dict(passed=good,issues=[] if good else ["Polytope, common invariance or dual objective failed"],value=primal,variables=nv,constraints=nc)

