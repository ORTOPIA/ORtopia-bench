import numpy as np


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


def generate(seed, scale="large"):
    rng=np.random.default_rng(seed)
    n={'small':8,'medium':42,'large':410}[scale]+2*slot(seed,scale)
    return dict(products=n,periods=20*n,price_interval=[1.,7.],context_dimension=1,views=rng.dirichlet(np.full(n,5.)).tolist(),gamma=.18,L=3.5,link='logistic',feedback='One view per period. Product-specific price uses observed context. Only purchases of the viewed product are observed.'),{}


def generate_oracle(secret_rng,d,a):
    rng=secret_rng
    n=d['products']
    t=d['periods']
    m=int(rng.integers(3,min(n,15)))
    z=[]
    for _ in range(500):
        v=rng.uniform([.5,-.75,-.9],[2.2,.75,-.48])
        if all(np.linalg.norm(v-u)>d['gamma'] for u in z):z.append(v)
        if len(z)==m:break
    assert len(z)==m
    classes=np.r_[np.arange(m),rng.integers(m,size=n-m)]
    rng.shuffle(classes)
    return dict(labels=classes,theta=np.array(z),context=rng.uniform(-1,1,t),view=rng.choice(n,t,p=d['views']),uniform=rng.random(t))


PROBLEM = "P0518"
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
    d.update(case=f"{tier}_{i+1:02d}",paper=19,minimum_per_dimension={"small":100, "medium":10000, "large":1000000}[tier])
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
