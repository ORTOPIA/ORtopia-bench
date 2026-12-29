import numpy as np


def generate(seed, scale="large"):
    rng=np.random.default_rng(seed)
    n,T={'small':(4,6),'medium':(10,20),'large':(28,64)}[scale]
    return dict(stores=n,periods=T,warehouse_units=float(n*T*rng.uniform(2.8,4.6)),opening_stock=rng.uniform(.5,2,n).tolist(),holding=rng.uniform(.65,1.25,n).tolist(),shortage=rng.uniform(3,6,n).tolist(),shipping=rng.uniform(.2,.6,n).tolist(),disposal=.12,support=[.75,8.5],density_bounds=[.25/7.75,1.75/7.75],actions='Any nonnegative continuous shipments in every period subject to remaining shared stock. Observe censored sales and remaining inventories.'),{}


def generate_oracle(secret_rng,d,a):
    n,T=d['stores'],d['periods']
    g=secret_rng.uniform(-.74,.74,n)
    u=secret_rng.random((T,n))
    y=2*u/(1-g+np.sqrt((1-g)**2+4*g*u))
    return dict(demand=.75+7.75*y,tilt=g)


PROBLEM = "P0514"
RETIRED_OPTIONS = {}


def regenerate_registered(case):
    """Reconstruct a released two-period instance from its tier and case index."""
    import importlib.util
    from pathlib import Path

    tier, number = case.split("_")
    i = int(number)-1
    if tier not in {"small","medium","large"} or not 0 <= i < (4 if tier=="medium" else 3):
        raise ValueError("Invalid case")
    path = Path(__file__).resolve().parent / "solver_code" / "methods" / "inputs.py"
    spec = importlib.util.spec_from_file_location("registered_inputs", path)
    inputs = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(inputs)
    d = inputs.generate(tier, i)
    d.update(case=f"{tier}_{i+1:02d}",paper=15,minimum_per_dimension={"small":100, "medium":10000, "large":1000000}[tier])
    return d


def registered_cli():
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser()
    parser.add_argument("--case", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    d = regenerate_registered(args.case)
    args.output.mkdir(parents=True,exist_ok=True)
    with (args.output / "instance.json").open("xb") as stream:
        if d["case"].startswith("small_"):
            text = json.dumps(d, separators=(",", ":"), allow_nan=False)
        else:
            text = json.dumps(d, indent=2, allow_nan=False) + "\n"
        stream.write(text.encode("utf8"))


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    if "--case" in sys.argv:
        registered_cli()
        raise SystemExit(0)
    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
