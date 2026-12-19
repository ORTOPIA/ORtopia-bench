"""Generate multistage capacity-planning instances in the original equation (8) data layout."""
import argparse
import json
from pathlib import Path
from tempfile import NamedTemporaryFile

import numpy as np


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
    # regardless of which facility serves the site. Demand is sampled per site.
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
        c = tariff[:,zone] + base_fee + rng.integers(0,4,sites)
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


def generate(case, output, seed=None):
    cases = [(tier, i) for tier, (_, _, count, _) in TIERS.items() for i in range(1, count+1)]
    ordinals = {f"I{i:03d}":i for i in range(1,len(cases)+1)}
    names = {f"{tier}_{i:02d}":pos for pos,(tier,i) in enumerate(cases,1)}
    if case in ordinals:
        pos, target = ordinals[case], Path(output)
    elif case in names:
        pos, target = names[case], Path(output)/"instance.json"
    else:
        raise ValueError(f"Unknown instance {case}")
    tier, index = cases[pos-1]
    seed = 20260726 + pos if seed is None else seed
    data = build(tier,index,seed)
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("w", encoding="utf-8", newline="\r\n") as stream:
        json.dump(data, stream, separators=(",",":"), allow_nan=False)
        stream.write("\n")
    return target


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--case", required=True, help="For example small_01 (directory output) or I001 (file output)")
    cli.add_argument("--output", type=Path, required=True)
    cli.add_argument("--seed", type=int, help="Override this case's seed")
    args = cli.parse_args()
    try:
        print(generate(args.case,args.output,args.seed))
    except ValueError as exc:
        cli.error(str(exc))
