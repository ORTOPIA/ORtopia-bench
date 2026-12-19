"""Input-only generator. Seeded independently of the solver and output files."""
import random

def construct(rng,n):
    if n<4:raise ValueError("use at least four regions")
    areas=[f"area{i}" for i in range(n)]
    hubs=["west","east"]
    items=["water","kits"]
    demand={a:{k:rng.randint(3,9) for k in items} for a in areas}
    x={h:{a:{k:demand[a][k]-1 if i%2==j else 0 for k in items} for i,a in enumerate(areas)} for j,h in enumerate(hubs)}
    used={h:{k:sum(row[k] for row in x[h].values()) for k in items} for h in hubs}
    vol={"water":2,"kits":1}
    cap={h:sum(used[h][k]*vol[k] for k in items) for h in hubs}
    stock={h:{k:used[h][k]+(0 if h=="west" and k=="water" else 3) for k in items} for h in hubs}
    cap["west"]+=3
    groups={"priority":areas[::2],"ordinary":areas[1::2]}
    d=dict(L=items,M=hubs,V=hubs,groups=groups,D=demand,Q=stock,Omega={"priority":3,"ordinary":1},omega_r=.9,omega_c=.1,UNV=vol,UNL=cap,NV={h:{v:int(v==h) for v in hubs} for h in hubs},CS={h:{k:round(rng.uniform(.8,1.2),6) for k in items} for h in hubs},CT={h:{a:{k:round(rng.uniform(1,5),7) for k in items} for a in areas} for h in hubs},u={a:round(rng.uniform(1,4),7) for a in areas},normalization={g:dict(F1_min=0,F1_max=1,F2_min=0,F2_max=10*sum(sum(demand[a].values()) for a in aa)) for g,aa in groups.items()})
    return d

def generate(seed, scale="large"):
    return construct(random.Random(seed),dict(small=8,medium=24,large=500000)[scale]),{}


PROBLEM = "P0310"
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
