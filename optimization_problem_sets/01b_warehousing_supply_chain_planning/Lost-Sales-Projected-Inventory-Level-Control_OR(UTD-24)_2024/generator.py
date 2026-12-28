"""Draw public lost-sales inputs or use --registered --scale to rebuild a fixed input."""
from pathlib import Path

PROBLEM = "P0519"
RETIRED_OPTIONS = {}


def slot(seed, scale):
    return seed % (4 if scale == "medium" else 3)


def generate(seed, scale="large"):
    import numpy as np

    j = slot(seed, scale)
    rng = np.random.default_rng(seed)
    return {
        "case": f"{scale}_{j + 1:02}",
        "scope": "long_run_continuous",
        "lead_time": int(rng.integers(2, 6)),
        "demand": [0, 1, 2, 4, 7],
        "masses": rng.dirichlet(np.ones(5) * 3).tolist(),
        "holding": 1.0 + j * 0.23,
        "lost": 3.6 + j * 0.37,
        "initial_inventory": 0,
        "order_domain": "nonnegative_real",
        "demand_process": "iid",
        "diagnostic_periods": {"small": 11, "medium": 90, "large": 840}[scale]+3*j,
        "model": "Infinite average lost sales, nonnegative real orders, empty initial pipeline.",
    }, {}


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
        number = int(data["case"].split("_")[-1])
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
