"""Invariant coupled polytope and globally optimal initial configuration under arbitrary switching."""
import numpy as np

def make_instance(base,instance_id,seed,target):
    p=base["parameters"]
    n=target+1+seed%19
    return dict(id=instance_id,target=target,n=n,variables=n,constraints=2*(n-1)+1,
                seed=seed,offset=int(sum(abs(x) for x in p["b"])*8)%33,
                activity_fraction=32+seed%29,
                switching="In y=Mx units the two modes shift by +1 or -2 modulo n and contract by 1/5 or 1/6; M is unit lower bidiagonal.")
def data(x):
    r=np.random.Generator(np.random.PCG64(x["seed"]))
    n=x["n"]
    cap=r.integers(1,6,n,dtype=np.int64)
    gain=r.integers(1,301+x["offset"],n,dtype=np.int64)
    return cap,gain,int(cap.sum())*x["activity_fraction"]//100
def advance(x,history):
    cap,g,budget=data(x)
    by_gain=np.bincount(g,weights=cap).astype(np.int64)
    avail=budget
    for price in range(len(by_gain)-1,0,-1):
        if avail<=by_gain[price]:break
        avail-=int(by_gain[price])
    idx=g==price
    allocation=np.clip(avail-(np.cumsum(cap[idx])-cap[idx]),0,cap[idx])
    value=-int(np.dot(cap[g>price],g[g>price])+np.sum(allocation)*price)
    return {"operation":"finish","result":{"value":value,"sense":"min","claim":"original_optimal","lower_bound":value,"upper_bound":value,
            "witness":{"cutoff":price,"tie_units":avail,"tie_order":"ascending index","state_reconstruction":"y_i=full above cutoff, empty below, fill ties in order. x_0=y_0 and x_i=y_i-x_(i-1)."},
            "proof":"Every mode maps the coupled polytope into itself, since maximal incoming capacity times contraction is at most the smallest capacity and the total falls. The empty word requires P. Sorting marginal returns under the total resource row gives primal-dual equality."}}

