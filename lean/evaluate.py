"""Export a plain problem or evaluate whole-model JSON locally, singly or in a batch."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "evaluation/meaning_pilot"))
import judge

ERROR_STAGES = {
    "dependency-unavailable", "reference-unavailable", "referee-timeout",
    "referee-resource-limit", "certificate-replay-error", "evaluator-error",
}


def input_bundle(pid, folder, lang):
    name = "problem_statement_plain_CN.md" if lang == "zh" else "problem_statement_plain.md"
    statement = folder / "problem_description/without_symbols" / name
    contract = judge.public_contract(pid)
    return {"problem": pid, "language": lang, "statement": statement.read_text(encoding="utf-8-sig"),
            "version": "whole-model-1", "coordinates": contract["coordinates"]}


def evaluate_one(pid, source, lean, validate_only):
    try:
        with source.open("rb") as f:
            raw = f.read(128001)
        if validate_only:
            return judge.validate_submission(pid, raw)
        return judge.evaluate(pid, raw, lean)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        return {"problem": pid, "stage": "evaluator-error", "whole": "not-graded", "reason": str(exc)[:1600]}


def batch_report(receipts):
    errors = [r["problem"] for r in receipts if r["stage"] in ERROR_STAGES]
    return {"submitted": len(receipts), "whole_counts": dict(Counter(r["whole"] for r in receipts)),
            "stage_counts": dict(Counter(r["stage"] for r in receipts)),
            "evaluator_errors": errors, "results": receipts}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", nargs="?", help="Problem ID, e.g. P0450")
    parser.add_argument("model", nargs="?", type=Path, help="UTF-8 JSON model")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--input", action="store_true", help="Export the plain statement and public coordinates")
    mode.add_argument("--list", action="store_true", help="Show the IDs registered for whole-model grading")
    mode.add_argument("--batch", type=Path, metavar="DIR", help="Read DIR/Pxxxx.json for each submitted ID")
    parser.add_argument("--lang", choices=("en", "zh"), help="Language of the exported statement (default en)")
    parser.add_argument("--validate-only", action="store_true", help="Check the input format without running Lean")
    parser.add_argument("--lean", default=os.getenv("LEAN_BIN") or shutil.which("lean"))
    parser.add_argument("--out", type=Path, help="Write a JSON receipt instead of printing it")
    args = parser.parse_args()
    folders = judge.problem_folders()
    if (args.list or args.batch) and args.problem:
        parser.error("Do not combine --list or --batch with a positional problem ID")
    if (args.input or args.list) and (args.model or args.validate_only):
        parser.error("Use --validate-only with a model or --batch")
    if args.lang and not args.input:
        parser.error("--lang requires --input")
    if not (args.list or args.batch) and args.problem not in folders:
        parser.error("Expected a registered whole-model problem ID. See --list or lean/README.md for coverage.")
    if args.list:
        result = sorted(folders)
        failed = False
    elif args.input:
        result = input_bundle(args.problem, folders[args.problem], args.lang or "en")
        failed = False
    else:
        if args.batch:
            files = sorted(p for p in args.batch.glob("*.json") if re.fullmatch(r"P[0-9]{4}\.json", p.name))
            if not files:
                parser.error("No Pxxxx.json submissions found")
            unknown = [p.stem for p in files if p.stem not in folders]
            if unknown:
                parser.error("No whole-model grader for " + ", ".join(unknown))
            pairs = [(p.stem, p) for p in files]
        elif args.model:
            pairs = [(args.problem, args.model)]
        else:
            parser.error("Supply a model JSON, --input, --list or --batch")
        if args.out and any(args.out.resolve() == p.resolve() for _, p in pairs):
            parser.error("The output file must differ from the submission")
        receipts = [evaluate_one(pid, path, args.lean, args.validate_only) for pid, path in pairs]
        result = batch_report(receipts) if args.batch else receipts[0]
        failed = any(r["stage"] in ERROR_STAGES for r in receipts)
    data = (json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()
    if args.out:
        args.out.write_bytes(data)
    else:
        sys.stdout.buffer.write(data)
    return 2 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
