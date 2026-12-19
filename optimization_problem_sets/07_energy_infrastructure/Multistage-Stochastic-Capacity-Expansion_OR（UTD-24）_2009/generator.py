"""Regenerate one of the ten public general multiple-expansion MP instances."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "solver_code" / "methods"))
from inputs import TIERS, make


def generate(case, output):
    base_seed = 20261130
    for tier, stages, count in TIERS:
        for ordinal in range(1, count+1):
            if case == f"{tier}_{ordinal:02d}":
                payload = make(tier, stages, ordinal, base_seed)
                raw = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
                registered = ROOT / "data_instances" / tier / f"I{ordinal:03d}" / "instance.json"
                if hashlib.sha256(raw).digest() != hashlib.sha256(registered.read_bytes()).digest():
                    raise ValueError("Generated instance differs from the registered bytes")
                output = Path(output)
                output.mkdir(parents=True, exist_ok=True)
                path = output / "instance.json"
                path.write_bytes(raw)
                return path
            base_seed += 1
    raise ValueError(f"Unknown case {case}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--case", required=True)
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    print(generate(args.case,args.output))
