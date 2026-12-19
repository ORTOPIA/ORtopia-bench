"""Submit one intentionally wrong infrastructure control per public problem."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import re
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "evaluation/meaning_pilot"))
import judge
from whole import basis


def opposite_direction(pid, folder):
    if pid == "P0448":
        return "max"  # The dual parameter produces a minimization instance.
    if basis.pilot.has_reference(pid):
        source = basis.LEAN / "evaluation" / pid / "Reference.lean"
    else:
        source = folder / "lean" / ("AllocationVariants.lean" if pid == "P0462" else "WholeReference.lean")
    texts = [source.read_text(encoding="utf8")]
    texts.extend((source.parent / n).read_text(encoding="utf8") for n in basis.reference_modules(source))
    senses = set(re.findall(r"sense\s*:=\s*\.(min|max)", "\n".join(texts)))
    if len(senses) != 1:
        raise ValueError(f"{pid}: check the direction of the regression control")
    return "min" if senses == {"max"} else "max"


def control(sense):
    return {"version": "whole-model-1", "sense": sense, "raw_type": ["pairType", "Plan", "Value"],
            "axes": {}, "bindings": {}, "observe": ["fst", ["raw"]],
            "roots": {"raw": "方案与申报目标值", "raw.fst": "业务方案", "raw.snd": "申报目标值"},
            "formulas": [
                {"kind": "input", "meaning": "允许任意输入", "expr": ["true"]},
                {"kind": "constraint", "meaning": "排除所有方案", "expr": ["false"]},
                {"kind": "objective", "meaning": "申报目标值", "expr": ["snd", ["raw"]]},
            ]}


def probe(pid, folder, lean):
    contract = judge.public_contract(pid)
    if not contract["whole_model_grading"] or not contract["coordinates"]:
        raise ValueError("missing public contract")
    direction = opposite_direction(pid, folder)
    submission = json.dumps(control(direction)).encode()
    validation = judge.validate_submission(pid, submission)
    if validation["stage"] != "valid-syntax":
        raise ValueError(validation)
    receipt = judge.evaluate(pid, submission, lean)
    if receipt["stage"] != "lean" or receipt["whole"] != "different":
        raise ValueError(receipt)
    return {"problem":pid, "control_sense":direction, "whole":receipt["whole"],
            **({"variants":receipt["variants"]} if "variants" in receipt else {})}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.getenv("LEAN_BIN") or shutil.which("lean"))
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--problem", nargs="+")
    args = parser.parse_args()
    if not args.lean or args.jobs < 1:
        parser.error("set LEAN_BIN and select at least one worker")
    folders = judge.problem_folders()
    ids = args.problem or sorted(folders)
    results, errors = [], []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = {pool.submit(probe, pid, folders[pid], args.lean): pid for pid in ids}
        for f in as_completed(futures):
            pid = futures[f]
            try:
                result = f.result()
            except Exception as exc:
                result = {"problem":pid, "error":str(exc)}
                errors.append(pid)
            print(json.dumps(result, ensure_ascii=True), flush=True)
            results.append(result)
    evidence = {"mode":"whole-only","test":"wrong-direction infrastructure control",
                "problems":sorted(results, key=lambda r:r["problem"])}
    args.out.write_bytes((json.dumps(evidence, indent=2, ensure_ascii=False)+"\n").encode())
    if errors:
        raise SystemExit(f"Interface errors: {errors}")


if __name__ == "__main__":
    main()
