"""Generate multistage capacity-planning inputs in the equation (8) data layout."""

import numpy as np


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


TIERS = {"small": (3, 16, 3, 100), "medium": (4, 675, 4, 10000),
         "large": (5, 32260, 3, 1000000)}


def build(tier, index, seed):
    periods, sites, _, threshold = TIERS[tier]
    rng = np.random.default_rng(seed)
    facilities = 3
    nodes = 2**periods - 1
    leaves = 2**(periods-1)
    zones = min(sites, 18)
    # Tariffs are set by service zone, with a site-specific handling fee paid
    # plus independent site-by-facility transport charges.
    zone = np.arange(sites) % zones
    rng.shuffle(zone)
    base_fee = rng.integers(1, 25, sites)
    base_demand = rng.integers(3, 16, sites)
    sensitivity = rng.integers(1, 5, sites)
    demand = [base_demand]
    for a in range(nodes-leaves):
        local = rng.integers(-2, 3, zones)[zone]
        for shock in (-1, 1):
            demand.append(np.maximum(1, demand[a]+local+shock*sensitivity+rng.integers(-1,2,sites)))
    service, capacities, maintenance = [], [], []
    for t in range(periods):
        tariff = rng.integers(1, 6, (facilities,zones))
        for i in range(facilities):
            tariff[i] += (np.arange(zones) % facilities != i)*rng.integers(3,9,zones)
        c = tariff[:,zone] + base_fee + rng.integers(1,2**20,(facilities,sites))/131072
        service.append(c.ravel().tolist())
        h = rng.integers(7,13,facilities)*max(1,sites//15)
        capacities.append(h.tolist())
        maintenance.append((h*rng.integers(2,6,facilities)).tolist())
    variables = nodes*(facilities + facilities*sites) + nodes-leaves + nodes-1
    rows = nodes*(sites+facilities)+nodes-1
    assert min(variables,rows)>threshold
    return {"metadata":{"layout":"scaled-8","instance_id":f"{tier}_{index:02}",
            "size":tier,"scale":variables,"seed":seed,"generator":"code","structural_rows":rows},
            "T":periods,"M":facilities,"N":sites,
            "tree":{"parent":{str(n):n//2 for n in range(2,nodes+1)},
                    "leaf_probability":{str(n):[1,leaves] for n in range(leaves,nodes+1)},
                    "demand":[x.tolist() for x in demand]},
            "period":{"service_cost":service,"maintenance_cost":maintenance,"unit_capacity":capacities},
            "risk":{"weight":rng.choice([0.25,0.5,0.75],periods-1).tolist(),
                    "confidence":rng.choice([0.5,0.75,0.875],periods-1).tolist()}}


def generate(seed, scale="large"):
    return build(scale,slot(seed,scale)+1,seed),{}


PROBLEM = "P0521"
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
