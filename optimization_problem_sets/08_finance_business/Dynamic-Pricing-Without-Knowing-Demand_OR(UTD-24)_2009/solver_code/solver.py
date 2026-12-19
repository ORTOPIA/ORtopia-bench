"""Solve a finite pricing instance and return its policy together with separate continuous-model bounds."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent / "methods"))
from finite_model import ROOT, digest, read, registered_directory, write


def submission(d, result):
    original = result["original_model"]
    return {
        "instance_id": d["instance_id"],
        "status": result["finite_solver_status"],
        "objective_value": result["finite_certificate"]["attained_regret"],
        "reference_evaluation": {
            "value_type": "finite_policy_worst_relative_regret",
            "value": result["finite_certificate"]["attained_regret_exact_rational"],
            "curve_specific_expected_revenue": result["curve_specific_expected_revenue"],
            "original_eq8_regret_bounds": original["original_regret_bounds"],
            "original_eq8_optimum": None,
        },
        "variables": {"policy_tree": result["policy_tree"]},
        "solver_metadata": {
            "instance_sha256": result["instance_sha256"],
            "original_model_sha256": digest(ROOT / "mathematical_model.tex"),
            "scale_counts_before_compression": {
                "variables": d["size_count"]["variables"],
                "constraints": d["size_count"]["structural_rows"],
                "scope": "Finite history formulation before presolve or opportunity-loss pruning.",
            },
            "original_reference": original["certificate_file"],
            "original_reference_sha256": original["certificate_sha256"],
        },
    }


def solve(path, output, time_limit=90, reference_output=None):
    from compute import solve as solve_finite
    with TemporaryDirectory() as temporary:
        raw_output = reference_output or Path(temporary) / "reference.json"
        result = solve_finite(path, raw_output, time_limit)
    answer = submission(read(path), result)
    write(output, answer)
    return answer


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--instance-file", "--instance", dest="instance", type=Path, required=True)
    cli.add_argument("--output", type=Path, required=True, help="Public solution JSON")
    cli.add_argument("--time-limit", type=float, default=90, help="Seconds per optimization attempt")
    cli.add_argument("--reference-output", type=Path, help="Optional detailed finite solve and bound certificate")
    args = cli.parse_args()
    outputs = [p.resolve() for p in (args.output, args.reference_output) if p]
    if len(outputs) != len(set(outputs)) or args.instance.resolve() in outputs or args.time_limit <= 0:
        cli.error("Use distinct input and output files and a positive time limit")
    answer = solve(args.instance, args.output, args.time_limit, args.reference_output)
    print(answer["instance_id"], answer["status"], answer["objective_value"])
