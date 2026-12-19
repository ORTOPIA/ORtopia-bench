"""Random hierarchical resource collaboration with critical resource loads."""
from fractions import Fraction as F
import random


def pair(q):
    return [q.numerator,q.denominator]


def generate(seed, scale="large"):
    rng=random.Random(int(seed))
    idx=seed%(4 if scale=="medium" else 3)
    n,r={"small":[(2,2),(3,3),(4,3)],"medium":[(5,5),(6,4),(7,5),(8,4)],
         "large":[(9,7),(12,6),(16,7)]}[scale][idx]
    key=f"{scale}_{idx+1:02}"
    limit={"small":100,"medium":10000,"large":1000000}[scale]
    supports=[]
    parents=[]
    shares=[]
    children=[]

    def build(resources,parent,remaining):
        node=len(supports)
        supports.append(set(resources))
        parents.append(parent)
        children.append([])
        if len(resources)==1:
            shares.append(remaining)
            return node
        # Independent split fractions are taken from the unconsumed
        # resource load, so every leaf sees a total load of exactly one.
        used=remaining*rng.choice([F(1,4),F(3,8),F(1,2)])
        shares.append(used)
        degree=rng.randint(2,min(len(resources),3))
        rng.shuffle(resources)
        cuts=[0]+sorted(rng.sample(range(1,len(resources)),degree-1))+[len(resources)]
        for left,right in zip(cuts,cuts[1:]):
            child=build(resources[left:right],node+1,remaining-used)
            children[node].append(child+1)
        return node

    build(list(range(n)),None,F(1))
    m=len(supports)
    incidence=[[int(i in g) for g in supports] for i in range(n)]
    mu=[rng.choice((1,2,4)) for j in range(m)]
    mu[:2]=rng.sample((1,2,4),2)
    laws=[dict(kind="exponential",mean=1/u) for u in mu]
    arrival=[dict(kind="exponential",mean=1.) for j in range(m)]
    leading=[x*y for x,y in zip(shares,mu)]
    deviation=[-x*F(rng.randint(3,18),32) for x in leading]
    arrivals=[dict(a=float(x),b=0,c=float(y)) for x,y in zip(leading,deviation)]
    loads=[]
    for row in incidence:
        value=sum(y/u for y,u,flag in zip(deviation,mu,row) if flag)
        loads.append(dict(a=[1,1],b=[0,1],c=pair(value)))
    initial=[rng.randint(0,4)/8 for j in range(m)]
    initial[0]=rng.choice([.5,.75,1.])
    counts=[int(r*x) for x in initial]
    derived=dict(service_rate=[pair(F(u)) for u in mu],
                 interarrival_cv=[[1,1] for j in range(m)],service_cv=[[1,1] for j in range(m)],
                 initial_limit=[initial],arrival_limit=list(map(float,leading)),resource_load=loads,
                 traffic_deviation_limit=[row["c"] for row in loads],
                 arrival_count=dict(epochs="derived.arrival_epochs"),
                 arrival_epochs=dict(increments="derived.interarrival_time",origin=0),
                 interarrival_time=dict(base="base_interarrival_laws",rates="arrival_rate_family"),
                 service_count=dict(epochs="derived.service_epochs"),service_epochs=dict(increments="service_laws",origin=0))
    p=dict(resource_count=n,job_type_count=m,system_index=r,incidence=incidence,derived=derived,
           base_interarrival_laws=arrival,service_laws=laws,arrival_rate_family=arrivals,
           holding_cost=[rng.randint(4,45)/8 for j in range(m)],discount_rate=rng.randint(8,28)/16,
           moment_radius=1.,probability_space=dict(kind="completed_uniform_product"),
           initial_queue_law=dict(atoms=[dict(limit=initial,offset=[0]*m,probability=1.)]))
    c=dict(family="laminar_random_hierarchy",provenance="Random nested resource sets and critical load decomposition.",
           parent_type=parents,all_present_alternatives=[[1],children[0]],initial_counts=counts,
           first_ancestor_dispatch=[1],limiting_class_load=[pair(x) for x in shares],witness_seed=int(seed),primitive_epochs=80)
    original=dict(instance_id=key,scale=n,size=scale,parameters=p,construction=c)
    nodes={"small":[18,22,30],"medium":[105,130,160,190],"large":[1600,1800,1900]}[scale][idx]
    return dict(id=key,seed=int(seed),paper="05",threshold=limit,base_instance=original,
                target_spatial_nodes=nodes+rng.randint(1,12),physical_clock_multiplier=rng.uniform(.75,1.55),
                holding_multipliers=[rng.uniform(.55,1.9) for j in range(m)]), {}


PROBLEM = "P0504"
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
