"""Input-only generator. Seeded independently of the solver and output files."""
import random

def draw(rng,size):
    if size<3:
        raise ValueError("Supply at least three intermodal nodes")
    nodes=[f"N{i}" for i in range(size)]
    orders=[dict(origin=nodes[i],destination=nodes[-1],quantity=rng.randint(3,8),due=2*(size-i)) for i in range(size-1)]
    loads=[sum(o["quantity"] for o in orders[:i+1]) for i in range(size-1)]
    arcs=[]
    def arc(i,j,capacity,mode):
        distance=rng.randint(10,30)
        return dict(origin=nodes[i],destination=nodes[j],mode=mode,distance=distance,time=distance/16,capacity=capacity,
            vehicle_capacity=rng.randint(4,8),fixed_cost=45,variable_cost=rng.randint(2,6),emission=.08,social_per_unit=.02,
            consolidation_cost=1,consolidation_emission=.1,road_vehicle_externality=.015 if mode=="Road" else 0)

    for i,order in enumerate(orders):
        j=rng.randint(i+1,size-1)
        order.update(destination=nodes[j],due=rng.uniform(1.2,2.1)*(j-i))
    orders[0]['destination']=nodes[-1]
    orders[1]['destination']=nodes[-2]
    for i in range(size-1):
        q=sum(o["quantity"] for k,o in enumerate(orders[:i+1]) if int(o["destination"][1:])>i)
        arcs.append(arc(i,i+1,max(2,q+rng.randint(-1,3)),rng.choice(("Road","Rail"))))
    for i in range(size-2):
        for j in {i+2,rng.randint(min(size-1,i+3),size-1)}:
            arcs.append(arc(i,j,rng.randint(3,12),rng.choice(("Road","Rail"))))
    scenarios=[dict(probability=.4,affected=[],reduction={},delay={})]
    for _ in range(2):
        affected=rng.sample(range(len(arcs)),max(6,size//10))
        scenarios.append(dict(probability=.3,affected=affected,
                         reduction={str(k):rng.uniform(.42,.84) for k in affected},
                         delay={str(k):rng.uniform(.15,.9) for k in affected}))
    model=dict(nodes=nodes,arcs=arcs,orders=orders,scenarios=scenarios,budget=rng.randrange(24000,25000),
               lost_cost=400,delay_cost=9,transfer_cost=2,transfer_time=.04,transfer_emission=.3,carbon_price=.08)
    return {"completed_model":model}

def generate(seed, scale="large"):
    return draw(random.Random(seed),dict(small=6,medium=12,large=709)[scale]),{}


PROBLEM = "P0199"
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
