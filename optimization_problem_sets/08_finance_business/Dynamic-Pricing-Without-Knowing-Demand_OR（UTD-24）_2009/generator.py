"""Regenerate a registered finite pricing case from the original market and observation calendar."""
import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "solver_code" / "methods"))
from finite_model import digest, instance, read, registered_directory, write
from pricing_support.pricing_bounds import make_instance


def generate(case, output, seed=20260727):
    cases = [f"{size}_{i:02d}" for size, count in (("small", 3), ("medium", 4), ("large", 3))
             for i in range(1, count + 1)]
    position = cases.index(case)
    market = make_instance(case, 20260727 + 1009 * position)
    registered = registered_directory(case.split("_")[0], case)
    if market != read(registered / "original_instance.json"):
        raise ValueError("Regenerated market does not match the registered original model")
    target = Path(output) / "instance.json"
    write(target, instance(market, seed))
    if seed == 20260727 and digest(target) != digest(registered / "instance.json"):
        raise ValueError("Regenerated finite instance differs from its registered bytes")
    return target


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--case", required=True)
    cli.add_argument("--output", type=Path, required=True)
    cli.add_argument("--seed", type=int, default=20260727, help="Seed for finite observation times")
    args = cli.parse_args()
    print(generate(args.case, args.output, args.seed))
