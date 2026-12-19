import numpy as np
def verify(x,p,history):
    g=x["pairs"];n=2*g;r=np.random.Generator(np.random.PCG64(x["public_seed"]))
    mean=-r.integers(60,195,n,dtype=np.int64);s=r.integers(1,4,n,dtype=np.int64)
    rng=np.random.Generator(np.random.PCG64(x["provider_seed"]))
    true=np.clip(np.rint(rng.normal(0,4,3)),-12,12).astype(np.int64)
    intercept=int(rng.integers(20,1000))
    c=mean+s*true[np.arange(n)%3];w=p["witness"];cut=w["cutoff"]
    costs=c.reshape(g,2);mins=costs.min(axis=1);k=x["units"]
    choices=np.flatnonzero(mins<cut).tolist();eq=np.flatnonzero(mins==cut)
    if len(choices)>k or len(choices)+len(eq)<k:return {"passed":False}
    pairs=np.sort(np.asarray(choices+eq[:k-len(choices)].tolist()))
    selected=2*pairs+(costs[pairs,1]<costs[pairs,0]).astype(np.int64)
    obj=intercept+int(c[selected].sum())
    dual=intercept+cut*k+int(np.minimum(mins-cut,0).sum())
    ok=(cut<0 and obj==dual and np.array_equal(true,w["learnt"]) and w["startup"]==[intercept,intercept+int(c[0])]
        and w["first_batch"]==[intercept+int(c[1]),intercept+int(c[2])] and w["last_batch"]==[obj,obj-int(c[selected[-1]])]
        and w["new_queries"]==x["new_budget"]==4 and x["batch"]==2 and n==x["variables"] and g+1==x["constraints"]
        and p["claim"]=="original_optimal" and obj==p["value"]==p["lower_bound"]==p["upper_bound"])
    return dict(passed=bool(ok),issues=[] if ok else ["Scalar transcript, primal or LP dual mismatch"],value=obj,variables=n,constraints=g+1)

