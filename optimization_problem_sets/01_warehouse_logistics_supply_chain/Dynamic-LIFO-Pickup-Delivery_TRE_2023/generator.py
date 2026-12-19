"""Input-only generator. Seeded independently of the solver and output files."""
import random


def generate(seed, scale="large"):
    r=random.Random(seed)
    n,nv,npick,ndrop=dict(small=(6,3,2,3),medium=(24,6,3,5),large=(112000,320,5,8))[scale]
    P=[f"p{i}" for i in range(npick)]
    D=[f"d{i}" for i in range(ndrop)]
    sites=P+D
    distance={x:{y:0 if x==y else r.randrange(2,9) for y in sites} for x in sites}
    travel={x:{y:34*z for y,z in row.items()} for x,row in distance.items()}
    fleet=[dict(id=f"v{i}",capacity=15,location=P[i%npick],available_seconds=0) for i in range(nv)]
    parents=[];lots=[]
    for i in range(n):
        p=P[i%npick] if i<npick else r.choice(P)
        q=D[i%ndrop] if i<ndrop else r.choice(D)
        release=600*(min(143, i//max(1,nv*3)))
        amounts=[r.randrange(2,8) for _ in range(r.randint(1,4))] if i else [3,4,5,6]
        common=dict(pickup=p,delivery=q,release_seconds=release,deadline_seconds=release+r.randint(480,2700))
        group=[dict(id=f"l{len(lots)+j}",parent_id=f"o{i}",quantity=x,load_seconds=r.randint(7,27),
                    unload_seconds=r.randint(6,23),**common) for j,x in enumerate(amounts)]
        parents.append(dict(id=f"o{i}",quantity=sum(amounts),load_seconds=sum(z['load_seconds'] for z in group),
                            unload_seconds=sum(z['unload_seconds'] for z in group),**common))
        lots.extend(group)
    docks={x:max(1,nv//(2*len(sites))+r.randint(0,nv//(2*len(sites)))) for x in sites}
    return dict(model_data=dict(parent_orders=parents,orders=lots,vehicles=fleet,vehicle_capacity=15,
                dock_capacity=docks,distance=distance,travel_seconds=travel,decision_seconds=600,
                gate_seconds=r.randint(10,45),**{'lambda':100})),{}


PROBLEM = "P0278"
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
