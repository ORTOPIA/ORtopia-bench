"""Replay whole-model regressions against the independent P0450 public AST."""
import argparse
import json
from pathlib import Path
import os
import shutil
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from whole import basis, general_kernel, general_terms


def project_raw(expr):
    if expr == ["raw"]:
        return ["fst", ["raw"]]
    if isinstance(expr, list):
        return [project_raw(child) for child in expr]
    return expr


def cases():
    path = Path(__file__).parent / "examples/P0450.json"
    model = json.loads(path.read_bytes())
    value = project_raw(model["value"])
    feasible = project_raw(model["feasible"])
    private = dict(model, observe=["fst", ["raw"]], value=value)
    redundant = dict(private, raw_type=["pairType", "Plan", "Nat"],
                     feasible=["and", feasible, ["eq", ["snd", ["raw"]], 0]])
    # One private branch retains every reference outcome; the other can report
    # an extra value for that same plan. Only candidate-to-reference can fail.
    flag = ["eq", ["snd", ["raw"]], ["boolTrue"]]
    extra = dict(private, raw_type=["pairType", "Plan", "Bool"], feasible=feasible,
                 value=["if", flag, value, ["add", value, 1]])
    return [
        ("independently-authored", model, "equivalent"),
        ("private-auxiliary", redundant, "equivalent"),
        ("objective-increased", dict(model, value=["add", model["value"], 1]), "different"),
        ("all-plans-excluded", dict(model, feasible=["false"]), "different"),
        ("extra-private-outcome", extra, "different"),
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.getenv("LEAN_BIN") or shutil.which("lean"))
    parser.add_argument("--budget-regression", action="store_true",
                        help="check the effect of one versus two alternate counterexample samples")
    args = parser.parse_args()
    if not args.lean:
        parser.error("set LEAN_BIN or pass --lean")
    scenarios = cases()
    pid = "P0450"
    public = general_terms.contract(pid, basis.rows.problem_dirs()[pid])
    if args.budget_regression:
        model = scenarios[0][1]
        limited = dict(model, accepts=["and", model["accepts"],
                       ["not", ["eq", ["field", ["parameter"], "later"], 2]]])
        candidate = general_terms.compile_model(limited, public)
        for budget, expected in ((1, "unknown"), (2, "different")):
            with patch.dict(os.environ, {"RCO_COUNTEREXAMPLE_BUDGET": str(budget)}):
                result = general_kernel.verify(pid, candidate, args.lean)
            print(json.dumps(result), flush=True)
            counter = result["additional_counterexamples"]["rules"]["fixed"]
            if (result["whole"] != expected or counter["attempted"] != budget
                    or counter["completed"] != budget or counter["constructible_inputs"] != budget):
                raise SystemExit(f"unexpected verdict or probe count at budget {budget}")
        return
    compiled = [general_terms.compile_model(doc, public) for _, doc, _ in scenarios]
    results = general_kernel.verify_many(pid, compiled, args.lean)
    for (name, _, expected), receipt in zip(scenarios, results):
        actual = receipt["whole"]
        print(json.dumps({"case": name, **receipt}, ensure_ascii=False))
        if actual != expected or not receipt.get("certificate"):
            raise SystemExit(f"{name}: expected {expected}, got {actual}")


if __name__ == "__main__":
    main()
