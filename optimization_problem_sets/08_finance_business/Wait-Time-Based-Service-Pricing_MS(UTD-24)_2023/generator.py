"""Draw public pricing inputs or use --registered --scale to rebuild a fixed input."""
import random
from pathlib import Path

PROBLEM = "P0509"
RETIRED_OPTIONS = {}


def slot(seed, scale):
    return seed % (4 if scale == "medium" else 3)


def generate(seed, scale="large"):
    r = random.Random(seed)
    a = r.uniform(3.3, 5.8)
    cap = r.uniform(1.8, 3.1)
    return {
        "id": f"{scale}_{slot(seed, scale) + 1:02}",
        "scope": "long_run_continuous",
        "service_cap_minutes": cap,
        "utility_linear": a,
        "utility_quadratic": 0.5,
        "waiting_cost": r.uniform(0.1, 0.5),
        "price_domain": [0, a],
        "initial_workload": 0,
        "arrival_rate": r.uniform(0.55, 1.4),
        "diagnostic_arrivals": {"small": 512, "medium": 16384, "large": 1000001}[scale],
        "model": ("Poisson arrivals. U(t)=utility_linear*t-utility_quadratic*t^2, linear "
                  "waiting cost. Continuous time and service durations. Infinite-run revenue."),
    }, {}


def service(d, wait, price):
    if "utility_linear" in d:
        a, q, c = d["utility_linear"], d["utility_quadratic"], d["waiting_cost"]
    else:
        a = d["utility_linear_coefficient_eighths"] / 8
        q, c = 0.5, d["waiting_cost_quarter_units"] / 4
    t = min(d["service_cap_minutes"], max(0.0, (a - price) / (2 * q)))
    return t if (a - price) * t - q * t * t >= wait * c else 0.0


def registered(scale):
    """Reconstruct the selected benchmark case independently of the seed."""
    import runpy

    path = Path(__file__).resolve().parent / "solver_code" / "methods" / "inputs.py"
    return runpy.run_path(str(path))["registered"](scale)


def main():
    import argparse
    import json
    import sys

    root = Path(__file__).resolve().parent
    shared = root.parent.parent.parent / "tools" / "generators" / "structured.py"
    if "--registered" not in sys.argv and shared.is_file():
        # Preserve the public CLI, including --suite, --case and output safeguards.
        import runpy

        runpy.run_path(str(shared))["main"](sys.modules[__name__])
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--registered", action="store_true")
    parser.add_argument("--scale", "--tier", "--level", choices=("small", "medium", "large"),
                        required=True)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--out", "--output-dir", "--output", type=Path)
    args = parser.parse_args()
    if args.registered:
        if args.seed is not None:
            parser.error("A registered instance has no random seed")
        data = registered(args.scale)
        number = int(data["id"].split("_")[-1])
        directory = root / "data_instances" / args.scale / f"I{number:03d}"
    else:
        seed = args.seed or 0
        if seed < 0:
            parser.error("seed must be nonnegative")
        data, _ = generate(seed, args.scale)
        directory = root / "data_instances" / "generated" / f"{args.scale}-1-{seed}"
    path = args.out or directory
    if path.suffix.lower() != ".json":
        path = path / "instance.json"
    raw = (json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != raw:
            parser.error(f"Refusing to overwrite {path}")
    else:
        with path.open("xb") as stream:
            stream.write(raw)
    print(path)


if __name__ == "__main__":
    main()
