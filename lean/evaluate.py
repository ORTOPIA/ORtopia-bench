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
import tempfile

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


def selected_interface(pid, requested):
    """Resolve a mixed run by problem ID only, before opening the submission."""
    if requested == "revised":
        from unified import r20

        return "r20" if pid in r20.supported() else "default"
    return requested


def schema_for(pid, interface):
    if selected_interface(pid, interface) == "r20":
        from unified import r20

        return r20.schema(pid)
    return encoding_schema(pid)


def _error(pid, exc):
    return {
        "problem": pid, "stage": "evaluator-error", "whole": "not-graded",
        "reason": str(exc)[:1600],
    }


def evaluate_bytes(pid, raw, lean, validate_only=False, interface="default", *, replay_proofs=None,
                   original=None, strict_source=False, proof_dir=None):
    """Public byte API, shared by the CLI, batch evaluator and Python callers.

    Keep certificate priority local to this invocation. Do not change process-wide
    settings when a service evaluates simultaneous requests.
    """
    from unified import supplement
    if interface not in ("default", "r20", "revised"):
        raise ValueError("Unknown interface")
    if replay_proofs is not None and not isinstance(replay_proofs, bool):
        raise TypeError("replay_proofs must be a boolean")
    from unified import scope_notes
    snapshot = bytes(raw)
    if strict_source:
        if validate_only:
            raise ValueError("A strict source comparison requires Lean")
        from whole import strict_source as contracts
        if pid in contracts.registry():
            executable = lean or os.environ.get("LEAN_BIN") or shutil.which("lean")
            return contracts.evaluate(pid, snapshot, bytes(original) if original is not None else None,
                                      executable, selected_interface(pid, interface), proof_dir)
    identity = scope_notes.submission_id.set(supplement.digest(snapshot))
    policy = supplement.prefer_installed.set(replay_proofs)
    try:
        import proof_limits
        if lean is None and not validate_only:
            lean = os.environ.get("LEAN_BIN") or shutil.which("lean")
        with proof_limits.proof_window():
            receipt = _current_bytes(pid, snapshot, lean, validate_only, interface)
            if original is not None and receipt.get("submission_sha256"):
                from unified import source32
                try:
                    source32.attach(receipt, bytes(original), snapshot)
                except (OSError, ValueError, RecursionError) as exc:
                    receipt.update(manuscript_status="source-audit-error", source_error=str(exc)[:500])
            if not validate_only and lean:
                from unified import completion
                receipt = completion.enrich(pid, snapshot, lean, receipt)
            return receipt
    finally:
        supplement.prefer_installed.reset(policy)
        scope_notes.submission_id.reset(identity)


def _current_bytes(pid, raw, lean, validate_only, interface):
    """Check an immutable snapshot. Never reopen the submission during a proof."""
    from unified import automatic
    actual = selected_interface(pid, interface)
    try:
        if actual == "r20":
            from unified import r20
            result = r20.check(pid, raw, lean, validate_only)
        elif validate_only:
            result = judge.validate_submission(pid, raw)
        else:
            result = judge.evaluate(pid, raw, lean)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError, RecursionError) as exc:
        result = _error(pid, exc)
    receipt = dict(result, requested_interface=interface, interface=actual)
    return automatic.attach(receipt, pid, raw)


def evaluate_one(pid, source, lean, validate_only, interface="default", *, original=None,
                 replay_proofs=None, strict_source=False, proof_dir=None):
    try:
        with source.open("rb") as f:
            raw = f.read(128001)
    except OSError as exc:
        from unified import automatic
        receipt = dict(_error(pid, exc), requested_interface=interface,
                       interface=selected_interface(pid, interface))
        return automatic.attach(receipt, pid, b"")
    return evaluate_bytes(pid, raw, lean, validate_only, interface, original=original,
                          replay_proofs=replay_proofs, strict_source=strict_source, proof_dir=proof_dir)


def batch_report(receipts, missing, interface="default"):
    from unified.automatic import EDITION
    from unified.completion import summary
    from unified.business import EDITION as business_edition
    errors = [r["problem"] for r in receipts if r["stage"] in ERROR_STAGES
              or r.get("automatic_check", {}).get("verdict") == "error"]
    return {
        "interface": interface,
        "scoring_edition": EDITION,
        **summary(receipts),
        "scoring_criterion": "PlanGraph.Strict.AllFeasible",
        "business_criterion": "BusinessDecision.Effective",
        "business_edition": business_edition,
        "primary_counts": "business_counts",
        "joint_graph_counts": dict(Counter(
            r.get("unified_check", {}).get("graph", "not-graded") for r in receipts)),
        "proof_extension_counts": dict(Counter(
            r.get("unified_check", {}).get("proof", "not-run") for r in receipts)),
        "business_counts": dict(Counter(
            r.get("business_check", r.get("automatic_check", {})).get("verdict", "not-run")
            for r in receipts
        )),
        "supplemental_evidence_counts": dict(Counter(
            r["supplemental_evidence"]["reason"] for r in receipts
            if r.get("supplemental_evidence") and r["supplemental_evidence"]["reason"]
            != r.get("automatic_check", {}).get("reason")
        )),
        "interface_counts": dict(Counter(r["interface"] for r in receipts)),
        "criterion": {
            "default": "lean-plan-1",
            "r20": "r20-plan-graph",
            "revised": "mixed",
        }[interface],
        "submitted": len(receipts),
        "automatic_counts": dict(Counter(
            r.get("automatic_check", {}).get("verdict", "not-run") for r in receipts
        )),
        "recovery_counts": dict(Counter(
            r["automatic_check"]["recovery_scope"] for r in receipts
            if r.get("automatic_check", {}).get("reason") == "full-recovery-proved"
        )),
        "mathematical_pass_counts": dict(Counter(
            r["automatic_check"]["mathematical_check"]["scope"] for r in receipts
            if r.get("automatic_check", {}).get("reason") == "reference-mathematics-proved"
        )),
        "reformulation_counts": dict(Counter(
            r["automatic_check"]["reformulation"]["scope"] for r in receipts
            if r.get("automatic_check", {}).get("reason") == "valid-reformulation-proved"
        )),
        "semantic_proof_counts": dict(Counter(
            r["automatic_check"]["semantic_evidence"]["kind"] for r in receipts
            if r.get("automatic_check", {}).get("semantic_evidence")
        )),
        "graph_only_undetermined": sum(
            bool(r.get("automatic_check", {}).get("refutes_public_graph_only")) for r in receipts
        ),
        "same_input_refutation_counts": dict(Counter(
            r["automatic_check"]["criterion"] for r in receipts
            if r.get("automatic_check", {}).get("reason") == "same-input-counterexample"
        )),
        "scoped_match_counts": dict(Counter(
            r["automatic_check"]["scoped_match"]["scope"] for r in receipts
            if r.get("automatic_check", {}).get("scoped_match")
        )),
        "whole_counts": dict(Counter(r["whole"] for r in receipts)),
        "business_status_counts": dict(Counter(r.get("business_status", "not-graded") for r in receipts)),
        "contract_counts": dict(Counter(r.get("contract_status", "not-graded") for r in receipts)),
        "manuscript_counts": dict(Counter(r.get("manuscript_status", "not-graded") for r in receipts)),
        "stage_counts": dict(Counter(r["stage"] for r in receipts)),
        "evaluator_errors": errors,
        "missing": missing,
        "results": receipts,
    }


def json_bytes(value, *, compact=False):
    options = {"separators": (",", ":")} if compact else {"indent": 2}
    return (json.dumps(value, ensure_ascii=False, allow_nan=False, **options) + "\n").encode()


def write_receipt(path, result):
    """Publish a complete file without replacing an existing name, even in a race."""
    tmp = tempfile.NamedTemporaryFile(dir=path.parent, prefix=f".{path.stem}-", delete=False)
    try:
        with tmp:
            tmp.write(json_bytes(result))
        os.link(tmp.name, path)
    finally:
        Path(tmp.name).unlink(missing_ok=True)


def load_interface_map(path, folders, alternatives):
    def pairs(values):
        out = dict(values)
        if len(out) != len(values):
            raise ValueError("Repeated ID in interface map")
        return out

    profiles = json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=pairs)
    if not isinstance(profiles, dict):
        raise ValueError("Expected a JSON object mapping problem IDs to interfaces")
    for pid, mode in profiles.items():
        if pid not in folders or mode not in ("default", "r20"):
            raise ValueError("Invalid interface for " + pid)
        if mode == "r20" and pid not in alternatives:
            raise ValueError("No r20 interface for " + pid)
    return profiles


def main():
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="Only a proof covering every feasible public plan paired with its exact value "
               "on all reference inputs can pass. Counterexamples include nonoptimal pairs. "
               "Supplemental interpretations do not override this verdict.",
    )
    parser.add_argument("problem", nargs="?", help="Problem ID, e.g. P0450")
    parser.add_argument("model", nargs="?", type=Path, help="UTF-8 JSON model")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--source-profiles", type=Path, metavar="BUNDLE",
        help="Rebuild exact source comparisons for registered inputs, separately from scoring",
    )
    mode.add_argument(
        "--complete-profiles", type=Path, metavar="BUNDLE",
        help="Verify whole-plan comparisons with the pinned second-stage inputs and proofs",
    )
    mode.add_argument(
        "--input", action="store_true", help="Export the plain statement without field hints"
    )
    mode.add_argument(
        "--schema", action="store_true", help="Export types and English field meanings for encoding"
    )
    mode.add_argument(
        "--export-schemas", type=Path, metavar="DIR", help="Export all encoding schemas separately"
    )
    mode.add_argument(
        "--example", action="store_true", help="Export a worked JSON example with --interface r20"
    )
    mode.add_argument(
        "--export-examples", type=Path, metavar="DIR",
        help="Export all 40 R20 examples to a new directory with --interface r20",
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
        "--receipts", type=Path, metavar="DIR",
        help="Save each completed batch receipt to DIR/Pxxxx.json without overwriting files",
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
    parser.add_argument(
        "--original", type=Path, metavar="JSON_OR_DIR",
        help="Audit a single original or Pxxxx.json originals. For --complete-profiles, use "
             "one frozen draft or a directory of Pxxxx.txt drafts.",
    )
    parser.add_argument("--lean", default=os.getenv("LEAN_BIN") or shutil.which("lean"))
    parser.add_argument("--out", type=Path, help="Write a JSON receipt instead of printing it")
    parser.add_argument("--restored-schema", action="store_true",
                        help="With --schema, show the separate, versioned supplementary contract")
    parser.add_argument(
        "--replay-proofs",
        action="store_true",
        help="Check the current submission with reviewed Lean certificates first. "
        "Return the certified scope without additional strict search on success.",
    )
    parser.add_argument(
        "--interface",
        choices=("default", "r20", "revised"),
        default="default",
        help="default uses the original 250 contracts. r20 selects 40 alternate contracts. "
        "revised uses those 40 contracts and the other 210 original contracts.",
    )
    parser.add_argument(
        "--interface-map", type=Path, metavar="JSON",
        help="Per-problem interface overrides for a mixed batch, chosen before grading.",
    )
    parser.add_argument("--strict-source", action="store_true",
                        help="Use reviewed source contracts for paired models and --original JSON. "
                             "Other problems retain their native whole-model checks.")
    parser.add_argument("--proof-dir", type=Path,
                        help="Save fresh Lean modules and audit logs for strict source comparisons")
    args = parser.parse_args()
    if args.proof_dir and not args.strict_source:
        parser.error("--proof-dir requires --strict-source")
    if args.strict_source:
        if (not args.original or not (args.batch or args.model) or args.validate_only
                or args.complete_profiles or args.source_profiles or args.replay_proofs
                or args.input or args.schema or args.example or args.list or args.capabilities
                or args.verify_routes or args.verify_adaptations or args.audit_library
                or args.export_all or args.export_schemas or args.export_examples):
            parser.error("--strict-source requires --original and a model or --batch, with Lean enabled")
        if args.out and os.path.lexists(args.out):
            parser.error("Choose a new path for the strict source receipt")
    if args.source_profiles is not None or args.complete_profiles is not None:
        if (args.validate_only or args.replay_proofs or args.require_all or args.lang
                or args.interface_map or args.restored_schema or args.interface != "default" or args.receipts):
            parser.error("Source comparisons have fixed, pinned interfaces and do not issue scores")
        if args.out and (args.out.exists() or args.out.is_symlink()):
            parser.error("Choose a new path for the source comparison receipt")
        from whole import profile_check
        try:
            report = profile_check.run(args.source_profiles or args.complete_profiles, args.lean,
                                       args.problem, args.model, args.original,
                                       args.jobs if args.jobs is not None else 1,
                                       complete=args.complete_profiles is not None)
            data = json_bytes(report)
            if args.out:
                with args.out.open("xb") as dest:
                    dest.write(data)
            else:
                sys.stdout.buffer.write(data)
            return 0 if report["verified"] == report["total"] else 2
        except (OSError, ValueError, RuntimeError, KeyError) as error:
            parser.error(str(error))
    if args.interface_map and (not args.batch or args.interface != "default"):
        parser.error("--interface-map requires --batch and the default interface")
    if args.restored_schema and not args.schema:
        parser.error("--restored-schema requires --schema")
    profiles = {}
    if args.receipts and not args.batch:
        parser.error("--receipts requires --batch")
    if (args.example or args.export_examples) and args.interface != "r20":
        parser.error("--example and --export-examples require --interface r20")
    if args.interface != "default" and (
        args.audit_library
        or args.capabilities
        or args.verify_routes
        or args.verify_adaptations
    ):
        parser.error("Proof-library and verification operations require --interface default")
    if args.original and not (args.model or args.batch):
        parser.error("--original requires a model or --batch")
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
    # Each invocation (including each worker) has its own proof priority.
    folders = judge.problem_folders()
    if args.interface == "r20":
        from unified import r20

        folders = {pid: folders[pid] for pid in r20.supported()}
    export_dir = args.export_all or args.export_schemas or args.export_examples
    catalogue = args.list or args.batch or export_dir
    if catalogue and args.problem:
        parser.error("Do not combine catalogue operations with a positional problem ID")
    if (args.input or args.list or export_dir or args.schema or args.example) and (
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
    if args.example or args.export_examples:
        from unified import structured20

    if args.list:
        result = sorted(folders)
        failed = False
    elif export_dir:
        directory = export_dir
        if args.out:
            parser.error("Bulk export writes one JSON file per problem. Omit --out")
        lang = args.lang or "en"
        try:
            directory.mkdir(parents=True, exist_ok=False)
            for pid in sorted(folders):
                if args.export_examples:
                    bundle = structured20.example(pid)
                elif args.export_schemas:
                    bundle = schema_for(pid, args.interface)
                else:
                    bundle = input_bundle(pid, folders[pid], lang)
                dest = directory / f"{pid}.json"
                with dest.open("xb") as f:
                    f.write(json_bytes(bundle, compact=bool(args.export_examples)))
        except OSError as exc:
            parser.error(f"Use a new writable directory for bulk export ({exc})")
        result = {"exported": len(folders), "directory": str(directory)}
        if args.export_all:
            result["language"] = lang
        failed = False
    elif args.example:
        result = structured20.example(args.problem)
        failed = False
    elif args.schema:
        if args.restored_schema:
            from unified import restore5
            try:
                result = restore5.schema(args.problem)
            except (KeyError, ValueError) as exc:
                parser.error(str(exc))
        else:
            result = schema_for(args.problem, args.interface)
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
            if args.interface_map:
                from unified import r20
                try:
                    profiles = load_interface_map(args.interface_map, folders, r20.supported())
                    if args.out and args.interface_map.resolve() == args.out.resolve():
                        raise ValueError("Output must not overwrite the interface map")
                except (OSError, ValueError) as error:
                    parser.error(str(error))
        elif args.model:
            pairs = [(args.problem, args.model)]
        else:
            parser.error("Supply a model JSON, --input, --list or --batch")
        originals = {}
        if args.original:
            if args.batch and not args.original.is_dir():
                parser.error("A batch requires a directory of originals")
            for pid, path in pairs:
                f = args.original / (pid + ".json") if args.batch else args.original
                if not f.is_file() or f.stat().st_size > 2_000_000:
                    parser.error(f"{pid}: expected an original JSON file of at most 2 MB")
                if args.out and (args.out.resolve() == f.resolve()
                                 or (args.out.exists() and args.out.samefile(f))):
                    parser.error("The output file must differ from the original")
                originals[pid] = f
        if args.out and any(
            args.out.resolve() == p.resolve()
            or (args.out.exists() and p.exists() and args.out.samefile(p))
            for _, p in pairs
        ):
            parser.error("The output file must differ from the submission")
        if args.receipts:
            try:
                args.receipts.mkdir(parents=True, exist_ok=True)
                for pid, _ in pairs:
                    path = args.receipts / f"{pid}.json"
                    if os.path.lexists(path) or (args.out and args.out.resolve() == path.resolve()):
                        parser.error(f"Receipt path already in use: {path}")
            except OSError as exc:
                parser.error(f"Cannot prepare --receipts directory ({exc})")

        def grade(pair):
            pid, path = pair
            result = evaluate_one(pid, path, args.lean, args.validate_only, profiles.get(pid, args.interface),
                                  original=originals[pid].read_bytes() if originals else None,
                                  replay_proofs=args.replay_proofs, strict_source=args.strict_source,
                                  proof_dir=args.proof_dir)
            if args.receipts:
                write_receipt(args.receipts / f"{pid}.json", result)
            return result

        try:
            if args.batch and args.jobs and args.jobs > 1:
                with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                    receipts = list(pool.map(grade, pairs))
            else:
                receipts = list(map(grade, pairs))
        except OSError as exc:
            parser.error(f"Cannot publish batch receipt ({exc})")
        result = batch_report(receipts, missing, args.interface) if args.batch else receipts[0]
        if args.strict_source and args.batch:
            source_rows = [r for r in receipts if r.get("mode") == "strict-source"]
            result.update(
                primary_counts="whole_counts",
                criterion="strict-source-or-native",
                scoring_criterion="SourceContract.Matches / PlanGraph.Strict.AllFeasible",
                source_scope_counts=dict(Counter(
                    r["strict_source"].get("scope", "unverified") for r in source_rows)),
                source_verified=sum(r["strict_source"]["status"] == "verified" for r in source_rows),
                native_checked=len(receipts) - len(source_rows),
            )
        if args.interface_map:
            result.update(interface="explicit-map", criterion="mixed", interface_overrides=profiles)
        from unified.completion import has_extension_error
        failed = any(has_extension_error(r) or r["stage"] in ERROR_STAGES or r.get("manuscript_status") == "source-audit-error"
                     or r["automatic_check"]["verdict"] == "error"
                     for r in receipts)
    data = json_bytes(result, compact=args.example)
    if args.out and args.strict_source:
        write_receipt(args.out, result)
    elif args.out:
        args.out.write_bytes(data)
    else:
        sys.stdout.buffer.write(data)
    return 2 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
