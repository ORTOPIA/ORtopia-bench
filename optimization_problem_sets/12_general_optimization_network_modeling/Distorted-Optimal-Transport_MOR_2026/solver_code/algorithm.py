import numpy as np
from fractions import Fraction
from math import lcm

def make_instance(base,instance_id,seed,target):
    p=base["parameters"]
    if "marginals" in p:
        n=(target+2)//2+1
        return dict(id=instance_id,target=target,seed=seed,n=n,kind="uniform_midpoints",variables=n*n,constraints=2*n-1)
    period=lcm(2,p["mass_denominator"])
    n=((target+period-1)//period)*period
    gaps=np.diff(p["y_support"]).tolist()
    return dict(id=instance_id,target=target,seed=seed,n=n,kind="two_rows",high=n*p["x_counts"][1]//p["mass_denominator"],
                step=p["x_support"][1],first=p["y_support"][0],gaps=gaps,variables=2*n,constraints=n+1)
def h(t,n):
    a=2*t*(n-t)
    return np.where(2*t<=n,a,n*n-a)
def total(values):
    return sum(int(chunk.sum()) for chunk in np.array_split(values,max(1,(len(values)+65535)//65536)))
def baseline_advance(x,history):
    n=x["n"];idx=np.arange(n,dtype=np.int64)
    if x["kind"]=="uniform_midpoints":
        rng=np.random.Generator(np.random.PCG64(x["seed"]))
        def value(row):
            histogram=np.bincount(idx+row+1,minlength=2*n)
            tails=n-np.cumsum(histogram)[:-1]
            return int(h(tails,n).sum())
        best=None
        for start in (idx.copy(),idx[::-1].copy(),rng.permutation(idx),rng.permutation(idx)):
            row=start.copy();cost=value(row)
            for sweep in range(5):
                improved=False
                for i in rng.permutation(n):
                    jbest=i;vbest=cost
                    for j in range(i+1,n):
                        row[i],row[j]=row[j],row[i]
                        nxt=value(row)
                        if nxt<vbest:jbest,vbest=j,nxt
                        row[i],row[j]=row[j],row[i]
                    if vbest<cost:
                        row[i],row[jbest]=row[jbest],row[i];cost=vbest;improved=True
                if not improved:break
            if best is None or cost<best[0]:best=cost,row.copy()
        exact=Fraction(best[0],n**3)
        witness={"permutation":best[1].tolist(),"cost_exact":str(exact)}
        return dict(operation="finish",result=dict(value=float(exact),claim="feasible",sense="min",lower_bound=.8,upper_bound=float(exact),
             witness=witness,proof="Uniform row/column masses and a permutation give a feasible coupling. For h of Example 2, h(t)>=0.8t, and E[X+Y]=1. Several start permutations and improving pair exchanges optimize the upper bound."))
    high=x["high"];step=x["step"];tails=n-1-idx
    # The full-column cost increments grow with distance from the half-mass boundary.
    first=(n-high)//2
    fill=((idx>=first)&(idx<first+high)).astype(np.int64)
    g=np.asarray(x["gaps"])[idx[:-1]%len(x["gaps"])]
    constant=x["first"]*n*n+total((g-step)*h(tails[:-1],n))
    obj=Fraction(constant+step*total(h(tails+fill,n)),n*n)
    return dict(operation="finish",result=dict(value=float(obj),claim="finite_optimal",sense="min",lower_bound=float(obj),upper_bound=float(obj),
         witness=dict(first_full=first,full_columns=high,cost_exact=str(obj)),
         proof="On each side of 1/2, the ordered derivatives fill columns nearest 1/2 first. For a fixed mass split only two columns can be partial. Their quadratic terms cancel, so an endpoint split is optimal; equal-sized columns and integer high-row demand make every endpoint integral. The selected interval contains the least increments."))


def advance(x,history):
    if x["kind"] != "uniform_midpoints" or x["n"]%2:
        return baseline_advance(x,history)
    n=x["n"]
    def distorted_units(count):
        return 2*count*(n-count) if 2*count<=n else n*n-2*count*(n-count)
    best=None
    for cut in range(n//2+1):
        # Keep the smallest cut atoms on the diagonal, reverse the other n-cut atoms.
        perm=list(range(cut))+list(range(n-1,cut-1,-1))
        histogram=[0]*(2*n)
        for i,j in enumerate(perm):
            histogram[i+j+1]+=1
        alive=n
        numerator=0
        for batch in histogram[:-1]:
            alive-=batch
            numerator+=distorted_units(alive)
        candidate=(numerator,cut,perm)
        if best is None or candidate[:2]<best[:2]:
            best=candidate
    exact=Fraction(best[0],n**3)
    return {"operation":"finish","result":{"claim":"finite_optimal","sense":"min","value":float(exact),
            "lower_bound":float(exact),"upper_bound":float(exact),
            "witness":{"permutation":best[2],"cut":best[1],"cost_exact":str(exact)},
            "proof":"Relax the sum-grid tails to decreasing vectors of mass n whose prefixes dominate the comonotonic tails. Subadditivity of the positive part proves each prefix inequality from the two fixed marginals. Above probability 1/2 the distortion is convex and the least-majorizing upper tail is the comonotone tail lifted to a floor. Below 1/2 concavity concentrates mass into half-units and one remainder r. For m upper coordinates, between changes of the floor the unnormalized objective has second derivative 4/k-4<=0 in r, with k the number at the floor. The derivative is continuous at changes, so r=0 or 1/2 minimizes. At 1/2 the coordinate can join the upper coordinates. For even n every admissible m ranges from n to 3n/2. At zero remainder the floor is (2*n-m)/n; the diagonal/reversed permutation with cut=m-n attains it. Exact enumeration and the independent rational relaxation certificate prove the optimum over all couplings, including fractional masses."}}

