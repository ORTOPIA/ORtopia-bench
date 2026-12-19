"""Empirical unconstrained-demand newsvendor LP with a nonnegative history-only order."""
import numpy as np
from fractions import Fraction
from math import lcm
DEN=1<<24

def observations(x):
    rng=np.random.Generator(np.random.PCG64(x["seed"]))
    n=x["sample_count"]
    cuts=np.cumsum(x["mass_units"])
    centers=np.asarray(x["atom_centers"],dtype=np.int64)
    choice=np.searchsorted(cuts,rng.integers(0,int(cuts[-1]),n),side="right")
    return centers[choice]*DEN + rng.integers(-DEN//2,DEN//2,n,dtype=np.int64)

def make_instance(base,instance_id,seed,target):
    p=base["parameters"];law=p["evaluation"]["true_demand_cdf"]
    atoms=law["atoms"];mass=[Fraction(str(w)) for w in law["probabilities"]]
    unit=lcm(*(f.denominator for f in mass))
    x=dict(id=instance_id,target=target,seed=seed,sample_count=target+max(25,target//10),
           atom_centers=atoms,mass_units=[int(f*unit) for f in mass],underage=int(p["underage_cost"]),overage=int(p["overage_cost"]),
           tick_denominator=DEN,law="IID historical draws from the base atomic mixture with an independent uniform dyadic half-unit perturbation on each side.")
    count=len(np.unique(observations(x)))
    x.update(variables=count+1,constraints=2*count)
    return x

def population(x,q):
    # Integrate exactly over every latent band without revealing the law during order selection.
    units=x["mass_units"];b,h=x["underage"],x["overage"]
    total=0
    for atom,weight in zip(x["atom_centers"],units):
        first=atom*DEN-DEN//2
        left=max(0,min(DEN,q-first))
        right=DEN-left
        over=left*(q-first)-left*(left-1)//2
        under=right*(first+left-q)+right*(right-1)//2
        total+=weight*(h*over+b*under)
    return str(Fraction(total,DEN*DEN*sum(units)))

def advance(x,history):
    data=observations(x)
    b,h=x["underage"],x["overage"]
    rank=(len(data)*b+b+h-1)//(b+h)
    q=max(0,int(np.partition(data,rank-1)[rank-1]))
    total=b*int(np.maximum(data-q,0).sum())+h*int(np.maximum(q-data,0).sum())
    exact=Fraction(total,len(data)*DEN)
    return {"operation":"finish","result":{"value":float(exact),"sense":"min","claim":"finite_optimal",
        "lower_bound":float(exact),"upper_bound":float(exact),"witness":{"order_ticks":q,"rank":rank,"empirical_cost_exact":str(exact),
        "true_policy_cost_exact":population(x,q),"epigraph_rule":"for each distinct historical demand take the larger of the signed underage and overage affine costs"},
        "proof":"The truncated empirical critical quantile satisfies the one-sided convex subgradient conditions. The separate test-law expected cost evaluates this fixed order."}}

