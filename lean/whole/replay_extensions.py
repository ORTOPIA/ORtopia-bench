"""Check the 44 P0500–P0543 reference ASTs and two controlled changes per AST."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "evaluation/meaning_pilot"))
import judge

IDS = tuple(f"P{i:04d}" for i in range(500, 544))
EXPECTED = {"reference": "equivalent", "projection": "equivalent", "reversed": "different"}


def project(tree):
    """Read the public plan from the first component of an internal pair."""
    if tree == ["raw"]:
        return ["fst", ["raw"]]
    if isinstance(tree, list):
        return [project(child) for child in tree]
    return tree


def cases(pid):
    doc = json.loads((HERE / "examples" / f"{pid}.json").read_bytes())
    # These fixtures have no private coordinates before the transformation.
    if set(doc) != {"version", "sense", "accepts", "feasible", "value"}:
        raise ValueError(f"unexpected fixture layout for {pid}")
    lifted = dict(doc, raw_type=["pairType", "Plan", "Unit"], observe=["fst", ["raw"]],
                  feasible=project(doc["feasible"]), value=project(doc["value"]))
    reversed_doc = dict(doc, sense={"min": "max", "max": "min"}[doc["sense"]])
    return {"reference": doc, "projection": lifted, "reversed": reversed_doc}


def probe(pid, lean):
    results = {}
    for name, doc in cases(pid).items():
        try:
            receipt = judge.evaluate(pid, json.dumps(doc).encode(), lean)
            results[name] = {key: receipt.get(key) for key in ("stage", "whole", "certificate")}
            if receipt["stage"] != "lean" or receipt["whole"] != EXPECTED[name]:
                results[name]["failure"] = receipt
        except Exception as exc:
            results[name] = {"failure": str(exc)}
    return {"problem": pid, "cases": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--lean", default=os.getenv("LEAN_BIN") or shutil.which("lean"))
    args = parser.parse_args()
    if args.jobs < 1 or not args.lean:
        parser.error("provide Lean and use at least one worker")
    rows = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for row in pool.map(lambda pid: probe(pid, args.lean), IDS):
            print(row["problem"], *(c.get("whole", "error") for c in row["cases"].values()), flush=True)
            rows.append(row)
    failures = [f"{row['problem']}/{name}" for row in rows
                for name, case in row["cases"].items() if "failure" in case]
    report = {"expected": EXPECTED, "problems": rows, "failures": failures}
    args.out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf8")
    if failures:
        raise SystemExit(f"Failed checks: {failures}")


if __name__ == "__main__":
    main()
