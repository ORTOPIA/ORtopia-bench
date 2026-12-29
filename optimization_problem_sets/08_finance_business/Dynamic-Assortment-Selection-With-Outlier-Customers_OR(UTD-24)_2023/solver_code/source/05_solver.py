"""Choose a fixed assortment from the two public policy inputs."""
import argparse
import json
from pathlib import Path
from policy57 import offer


def solve(instance):
    # The evaluator alone handles private utilities and regret.
    chosen = offer(instance["revenue_thousandths"], instance["K"])
    return {"policy": {"uses_public_fields": ["revenue_thousandths", "K"],
                       "offers_all_periods_zero_based": list(chosen)}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--instance", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = solve(json.loads(args.instance.read_bytes()))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
