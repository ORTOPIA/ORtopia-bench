import random

def generate(seed,scale="large"):
    size={"small":3,"medium":6,"large":250}[scale]
    rng=random.Random(seed)
    T,v=16+2*size,2*size
    lines=[dict(physical_stations=size,offset=[2*j for j in range(v)],dwell=[1]*v,
                capacity=rng.randint(7,13),min_services=3,max_services=5,
                min_headway=3,max_headway=6,service_cost=rng.randint(8,18)) for _ in range(3)]
    weights=rng.sample(range(2,12),3)
    scenarios=[]
    for s,w in enumerate(weights):
        arrivals=[]; alighting=[]
        for l,line in enumerate(lines):
            table=[[rng.randint(0,6 if s==l else 4) for t in range(T)] for j in range(v-1)]+[[0]*T]
            table[0][:3]=[line["capacity"],1,1]
            arrivals.append(table)
            alighting.append([rng.randint(2,7)/10 for j in range(v-1)]+[1.])
        scenarios.append(dict(id=s+1,probability=w/sum(weights),arrivals=arrivals,alighting=alighting))
    transfers=[dict(from_line=i,to_line=j,from_station=h,to_station=k,walk=rng.randint(1,2),ratio=rng.choice([.4,.5,.6]))
               for i,j,h,k in [(0,1,1,1),(1,2,2,1),(2,0,1,2),(1,0,1,1)]]
    return dict(tau=1,intervals=T,lines=lines,transfers=transfers,scenarios=scenarios,
                mu=.1,epsilon=8,seed=seed),{}


PROBLEM = "P0412"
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
