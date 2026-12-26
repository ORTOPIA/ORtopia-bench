"""Export a plain problem or evaluate whole-model JSON locally, singly or in a batch."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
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
    "dependency-unavailable",
    "reference-unavailable",
    "referee-timeout",
    "referee-resource-limit",
    "certificate-replay-error",
    "certificate-audit-error",
    "evaluator-error",
}


def input_bundle(pid, folder, lang):
    name = "problem_statement_plain_CN.md" if lang == "zh" else "problem_statement_plain.md"
    statement = folder / "problem_description/without_symbols" / name
    return {
        "problem": pid,
        "language": lang,
        "statement": statement.read_text(encoding="utf-8-sig"),
        "version": "whole-model-1",
    }


def encoding_schema(pid):
    """Keep field hints out of the statement seen during independent modeling."""
    return judge.public_contract(pid)["coordinates"]


def evaluate_one(pid, source, lean, validate_only, interface="default"):
    try:
        with source.open("rb") as f:
            raw = f.read(128001)
        if interface == "r20":
            from unified import r20

            return r20.check(pid, raw, lean, validate_only)
        if validate_only:
            return judge.validate_submission(pid, raw)
        return judge.evaluate(pid, raw, lean)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        return {
            "problem": pid,
            "stage": "evaluator-error",
            "whole": "not-graded",
            "reason": str(exc)[:1600],
        }


def batch_report(receipts, missing):
    errors = [r["problem"] for r in receipts if r["stage"] in ERROR_STAGES]
    return {
        "criterion": "lean-plan-1",
        "submitted": len(receipts),
        "whole_counts": dict(Counter(r["whole"] for r in receipts)),
        "business_counts": dict(Counter(r.get("business_status", "not-graded") for r in receipts)),
        "stage_counts": dict(Counter(r["stage"] for r in receipts)),
        "evaluator_errors": errors,
        "missing": missing,
        "results": receipts,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", nargs="?", help="Problem ID, e.g. P0450")
    parser.add_argument("model", nargs="?", type=Path, help="UTF-8 JSON model")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--input", action="store_true", help="Export the plain statement without field hints"
    )
    mode.add_argument(
        "--schema", action="store_true", help="Export types and Chinese field meanings for encoding"
    )
    mode.add_argument(
        "--export-schemas", type=Path, metavar="DIR", help="Export all encoding schemas separately"
    )
    mode.add_argument(
        "--export-all", type=Path, metavar="DIR", help="Export all inputs to a new directory"
    )
    mode.add_argument(
        "--list", action="store_true", help="Show the IDs registered for whole-model grading"
    )
    mode.add_argument(
        "--batch", type=Path, metavar="DIR", help="Read DIR/Pxxxx.json for each submitted ID"
    )
    mode.add_argument(
        "--audit-library",
        choices=["all", *(f"r{i}" for i in range(20, 29))],
        help="Recompile fixed mathematical lemmas only. No submission verdict.",
    )
    mode.add_argument(
        "--verify-adaptations",
        action="store_true",
        help="Rebuild and test the 183 supplemental proof groups on synthetic controls",
    )
    mode.add_argument(
        "--verify-routes",
        action="store_true",
        help="Lean controls on the registered model interfaces, without scoring submissions",
    )
    mode.add_argument(
        "--capabilities", action="store_true", help="Show proof routes and limitations"
    )
    parser.add_argument(
        "--require-all", action="store_true", help="Reject an incomplete --batch before grading"
    )
    parser.add_argument(
        "--jobs", type=int, help="Concurrent workers for batches and verification (default 1)"
    )
    parser.add_argument(
        "--lang", choices=("en", "zh"), help="Language of the exported statement (default en)"
    )
    parser.add_argument(
        "--validate-only", action="store_true", help="Check the input format without running Lean"
    )
    parser.add_argument("--lean", default=os.getenv("LEAN_BIN") or shutil.which("lean"))
    parser.add_argument("--out", type=Path, help="Write a JSON receipt instead of printing it")
    parser.add_argument(
        "--replay-proofs",
        action="store_true",
        help="Check the current submission with reviewed Lean certificates first. "
        "Return the certified scope without additional strict search on success.",
    )
    parser.add_argument(
        "--interface",
        choices=("default", "r20"),
        default="default",
        help="Use the explicit R20 contract on its registered subset",
    )
    args = parser.parse_args()
    if args.interface == "r20" and (
        args.replay_proofs
        or args.audit_library
        or args.capabilities
        or args.verify_routes
        or args.verify_adaptations
    ):
        parser.error(
            "Select --interface r20 only for contract operations or current model checking"
        )
    schema_for = encoding_schema
    if args.interface == "r20":
        from unified import r20

        schema_for = r20.schema
    if args.audit_library or args.capabilities or args.verify_routes or args.verify_adaptations:
        if args.model or args.validate_only or args.replay_proofs or args.require_all or args.lang:
            parser.error("Library operations do not accept a model or scoring options")
        if args.jobs is not None and (args.jobs < 1 or args.capabilities):
            parser.error("Use a positive --jobs with --verify-routes or --audit-library")
        if args.problem and args.problem not in judge.problem_folders():
            parser.error("Unknown problem ID")
        from unified import library

        if args.capabilities:
            from unified.pipeline import capabilities

            result = capabilities(args.problem)
            failed = False
        elif args.verify_routes or args.verify_adaptations:
            if args.verify_adaptations:
                from unified import adaptation_controls as controls
            else:
                from unified import controls

            try:
                result = controls.run(args.problem, args.lean, args.jobs or 1)
            except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
                parser.error(str(exc))
            failed = result["tested"] != result["passed"]
        else:
            try:
                result = library.run(args.audit_library, args.problem, args.lean, args.jobs or 1)
            except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
                parser.error(str(exc))
            failed = result["plans"] != result["verified"]
        data = (json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode()
        if args.out:
            args.out.write_bytes(data)
        else:
            sys.stdout.buffer.write(data)
        return 2 if failed else 0
    if args.replay_proofs and (args.validate_only or not (args.batch or args.model)):
        parser.error("--replay-proofs requires a model or --batch and runs Lean")
    if args.replay_proofs:
        from whole import reviewed_proofs

        reviewed_proofs.REPLAY_FIRST = True
    folders = judge.problem_folders()
    if args.interface == "r20":
        folders = {pid: folders[pid] for pid in r20.supported()}
    catalogue = args.list or args.batch or args.export_all or args.export_schemas
    if catalogue and args.problem:
        parser.error("Do not combine catalogue operations with a positional problem ID")
    if (args.input or args.list or args.export_all or args.schema or args.export_schemas) and (
        args.model or args.validate_only
    ):
        parser.error("Use --validate-only with a model or --batch")
    if args.lang and not (args.input or args.export_all):
        parser.error("--lang requires --input or --export-all")
    if not args.batch and (args.require_all or args.jobs is not None):
        parser.error("--require-all and --jobs require --batch")
    if args.jobs is not None and args.jobs < 1:
        parser.error("--jobs must be positive")
    if not catalogue and args.problem not in folders:
        parser.error(
            "Expected a registered whole-model problem ID. See --list or lean/README.md for coverage."
        )
    if args.list:
        result = sorted(folders)
        failed = False
    elif args.export_all or args.export_schemas:
        directory = args.export_all or args.export_schemas
        if args.out:
            parser.error("Bulk export writes one JSON file per problem. Omit --out")
        lang = args.lang or "en"
        try:
            directory.mkdir(parents=True, exist_ok=False)
            for pid in sorted(folders):
                bundle = (
                    schema_for(pid)
                    if args.export_schemas
                    else input_bundle(pid, folders[pid], lang)
                )
                dest = directory / f"{pid}.json"
                with dest.open("x", encoding="utf8") as f:
                    json.dump(bundle, f, ensure_ascii=False, indent=2, allow_nan=False)
                    f.write("\n")
        except OSError as exc:
            parser.error(f"Use a new writable directory for bulk export ({exc})")
        result = {"exported": len(folders), "directory": str(directory)}
        if args.export_all:
            result["language"] = lang
        failed = False
    elif args.schema:
        result = schema_for(args.problem)
        failed = False
    elif args.input:
        result = input_bundle(args.problem, folders[args.problem], args.lang or "en")
        failed = False
    else:
        if args.batch:
            files = sorted(
                p for p in args.batch.glob("*.json") if re.fullmatch(r"P[0-9]{4}\.json", p.name)
            )
            if not files:
                parser.error("No Pxxxx.json submissions found")
            unknown = [p.stem for p in files if p.stem not in folders]
            if unknown:
                parser.error("No whole-model grader for " + ", ".join(unknown))
            missing = sorted(set(folders) - {p.stem for p in files})
            if missing and args.require_all:
                parser.error("Missing submissions: " + ", ".join(missing))
            pairs = [(p.stem, p) for p in files]
        elif args.model:
            pairs = [(args.problem, args.model)]
        else:
            parser.error("Supply a model JSON, --input, --list or --batch")
        if args.out and any(args.out.resolve() == p.resolve() for _, p in pairs):
            parser.error("The output file must differ from the submission")
        if args.batch and args.jobs and args.jobs > 1:
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                receipts = list(
                    pool.map(
                        lambda pair: evaluate_one(
                            *pair, args.lean, args.validate_only, args.interface
                        ),
                        pairs,
                    )
                )
        else:
            receipts = [
                evaluate_one(pid, path, args.lean, args.validate_only, args.interface)
                for pid, path in pairs
            ]
        result = batch_report(receipts, missing) if args.batch else receipts[0]
        if args.interface == "r20" and args.batch:
            result.update(interface="r20", criterion="r20-plan-graph")
        failed = any(r["stage"] in ERROR_STAGES for r in receipts)
    data = (json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()
    if args.out:
        args.out.write_bytes(data)
    else:
        sys.stdout.buffer.write(data)
    return 2 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
