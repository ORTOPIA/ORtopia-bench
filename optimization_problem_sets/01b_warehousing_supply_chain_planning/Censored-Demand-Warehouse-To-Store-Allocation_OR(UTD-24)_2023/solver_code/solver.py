"""Compute the benchmark's registered policy and its model-specific objective evaluation."""
import argparse
import hashlib
import json
import sys
from pathlib import Path

METHODS = Path(__file__).resolve().parent / "methods"
sys.path.insert(0, str(METHODS))
from compute import compute
from layout import policy_for, scalar_objective


def solve(instance, output):
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled to check all mathematical conditions.")
    instance = Path(instance)
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    raw = instance.read_bytes()
    data = json.loads(raw)
    case = data.get("id", data.get("case"))
    if data.get("periods") == 2 and "prior_probability_type1" in data:
        from finite_policy import policy
        return {"instance_id":case, "variables":policy(data),
                "instance_sha256":hashlib.sha256(raw).hexdigest()}
    from registered_cases import CASES as registry
    if case not in registry or hashlib.sha256(raw).hexdigest() != registry[case]["input_sha256"]:
        raise ValueError("Input does not match its registered benchmark case.")
    meta = registry[case]
    value, result, assets = compute(instance, data, case, output)
    return {"instance_id":case, "status":meta["status"], "objective_value":scalar_objective(value),
            "variables":policy_for(data, result, assets),
            "reference_evaluation":{"value":value, "value_type":meta["value_type"], "value_scope":meta["value_scope"]},
            "solver_metadata":{"instance_sha256":meta["input_sha256"], "sidecars_sha256":assets}}


def main():
    if len(sys.argv) == 3 and not sys.argv[1].startswith("-"):
        sys.argv[1:] = ["--instance", sys.argv[1], "--output", sys.argv[2]]
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--instance-file","--instance",dest="instance",required=True,type=Path)
    cli.add_argument("--output",required=True,type=Path,help="JSON output; any computed policy assets are written beside it.")
    args = cli.parse_args()
    if args.output.resolve() == args.instance.resolve():
        cli.error("Use a separate output path for the solution.")
    result = solve(args.instance, args.output.parent)
    args.output.write_text(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False)+"\n",encoding="utf8")
    print(args.output)


if __name__ == "__main__":
    main()
