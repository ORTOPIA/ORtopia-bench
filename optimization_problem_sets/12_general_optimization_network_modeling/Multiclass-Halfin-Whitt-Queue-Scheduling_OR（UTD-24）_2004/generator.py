"""Generate Halfin–Whitt primitives and recompute finite and diffusion quantities."""
import math
import random


def generate(seed, scale="large"):
    r=random.Random(int(seed))
    idx=seed%(4 if scale=="medium" else 3)
    key=f"{scale}_{idx+1:02}"
    m={"small":[2,2,3],"medium":[4,5,6,7],"large":[8,10,12]}[scale][idx]
    limit={"small":100,"medium":10000,"large":1000000}[scale]
    published=key=="small_01"
    if published:
        # Keep Section 7's quoted six physical inputs unchanged.
        mu=[1.,1.5]
        gamma=[.5,1.]
        h=[1.,1.5]
        penalty=[1.,1.5]
        alpha,theta=.1,1.
    else:
        mu=[i/16 for i in r.sample(range(12,34),m)]
        gamma=[r.choice([g for g in range(1,45) if g/16!=u])/16 for u in mu]
        h=[r.randint(4,42)/16 for _ in range(m)]
        penalty=[r.randint(6,40)/16 for _ in range(m)]
        theta=r.randint(-6,6)/8
        alpha=r.randint(2,12)/16
    # Positive random composition of 64 workload units keeps all finite
    # nominal server allocations integral. Vary N at fixed shares and rates.
    while True:
        cuts=[0]+sorted(r.sample(range(1,64),m-1))+[64]
        units=[b-a for a,b in zip(cuts,cuts[1:])]
        if len(set(units))>1:
            break
    z=[x/64 for x in units]
    root=8*r.randint(1,5)
    N=root*root
    rho=1-theta/root
    arrival=[u*s*(N-theta*root) for u,s in zip(mu,z)]
    c=[a+g*b for a,g,b in zip(h,gamma,penalty)]
    var=[2*u*s for u,s in zip(mu,z)]
    sigma=[math.sqrt(v) for v in var]
    def diagonal(v):
        return [[value if i==k else 0. for k in range(m)] for i,value in enumerate(v)]
    drift=dict(intercept=[-theta*u for u in mu],state_diagonal=[-g for g in gamma],
               action_diagonal=[g-u for g,u in zip(gamma,mu)])
    derived=dict(z=z,c=c,sigma=sigma,sigma_squared=var,Sigma=diagonal(sigma),Sigma_squared=diagonal(var),
                 cost_rate=dict(weights=c),drift=drift)
    x=[r.randint(-2,2)/4 for _ in range(m)]
    p=dict(m=m,mu=mu,gamma=gamma,alpha=alpha,theta=theta,h=h,p=penalty,x=x,e=[1]*m,
           finite_system=dict(N=N,rho=rho),derived=derived,
           noise=dict(basis="canonical_wiener_usual",process="standard_brownian"))
    p["lambda"]=arrival
    j=min(range(m),key=lambda i:(c[i],-i))
    alloc=[int(N*s) for s in z]
    pop=alloc.copy()
    pop[j]+=1
    event=dict(a=alloc,q=pop,arrival=arrival,completion=[u*v for u,v in zip(mu,alloc)],
               abandonment=[g*(x-y) for g,x,y in zip(gamma,pop,alloc)],centered_cost_rate=c[j]/root,
               order="Observe q, choose a, then apply arrival, completion and abandonment intensities conditional on this pre-event pair.")
    examples=[]
    for state in [x,[0]*m,[-1]*m,[1]*m]:
        action=state.copy()
        backlog=max(0,sum(state))
        action[j]-=backlog
        b=[-theta*u-g*(y-v)-u*v for u,g,y,v in zip(mu,gamma,state,action)]
        examples.append(dict(state=state,action=action,drift=b,cost_rate=c[j]*backlog))
    construction=dict(origin="Section 7 physical constants, generated shares and state" if published else "Seeded heterogeneous physical inputs",
                      workload_units=units,reference_root_N=root,finite_event_example=event,
                      policy=dict(kind="all_waiting_in_one_class",observation="current_state",waiting_class_zero_based=j),
                      policy_provenance="Feasible diagnostic policy minimizing instantaneous waiting cost.",
                      witness_states=examples,arrival_construction="Equation (11), N=root squared.",
                      diffusion_intercept_convention="Printed (16), -theta*mu_i.")
    base=dict(instance_id=key,size=scale,scale=m,parameters=p,construction=construction)
    shape=[3]*m
    while math.prod(shape)<max(10,limit//12):
        k=r.choice([i for i in range(m) if shape[i]==min(shape)])
        shape[k]+=2
    shape[r.randrange(m)]+=2
    spacing={"small":.5,"medium":.45,"large":.375}[scale]
    return dict(id=key,seed=int(seed),paper="08",threshold=limit,base_instance=base,
                spacing=spacing,shape=shape,axis_spacing=[spacing*r.uniform(.7,1.35) for _ in range(m)],
                cost_multipliers=[1.]*m), {}


PROBLEM = "P0507"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
