"""Replay Lean proofs and verify a candidate row or a certified model reformulation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
import reformulations
from proof_limits import PROOF_SECONDS
from row_auto import AUTO, refine_unknown


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def problem_dirs():
    sources = json.loads((HERE / "sources.json").read_text(encoding="utf-8"))
    dirs = {pid: ROOT / entry["folder"] for pid, entry in sources.items()}
    if not dirs or len(set(dirs.values())) != len(dirs):
        raise ValueError("Missing or duplicate problem folders in lean/sources.json")
    return dirs, {pid: entry["model_sha256"] for pid, entry in sources.items()}


def source_digest(data):
    return hashlib.sha256(data.replace(b"\r\n", b"\n")).hexdigest()


def scope_and_line(standard):
    scope = re.findall(r"^-- Scope: (.+)$", standard, re.M)
    lines = re.findall(r"^-- Source: L(\d+)\s*$", standard, re.M)
    if len(scope) != 1 or len(lines) != 1:
        raise ValueError("Expected one Scope comment and one Source line")
    return scope[0].strip(), int(lines[0])


def audit(output, names):
    for name in names:
        pattern = re.escape(f"'{name}'") + r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        results = re.findall(pattern, output)
        if len(results) != 1:
            raise ValueError(f"Missing or ambiguous axiom audit for {name}")
        used = {a.strip() for a in results[0].split(",") if a.strip()}
        if used - ALLOWED_AXIOMS:
            raise ValueError(f"{name} depends on {sorted(used - ALLOWED_AXIOMS)}")


def run_lean(lean, work, args, source=None, timeout=PROOF_SECONDS):
    result = subprocess.run([lean, *args], cwd=work, input=source, capture_output=True,
                            env=dict(os.environ, LEAN_PATH=str(work), ELAN_TOOLCHAIN="leanprover/lean4:v4.8.0"),
                            encoding="utf-8", timeout=timeout)
    output = result.stdout + result.stderr
    if result.returncode or re.search(r"(?m)^.*:\d+:\d+: warning:", output):
        raise ValueError(output.strip() or f"Lean exited with {result.returncode}")
    return output


def check_one(pid, folder, digests, lean, row_module, candidate, certificate, timeout):
    standard_text = (folder / "lean/Standard.lean").read_text(encoding="utf-8")
    tex = (folder / "mathematical_model.tex").read_bytes()
    scope, line = scope_and_line(standard_text)
    if source_digest(tex) != digests[pid] or not 1 <= line <= len(tex.splitlines()):
        raise ValueError("mathematical_model.tex changed or source line invalid; review the cited row")

    with tempfile.TemporaryDirectory(prefix=f"rco-{pid}-") as temporary:
        work = Path(temporary)
        def compile_file(path, name):
            shutil.copyfile(path, work / name)
            run_lean(lean, work, ["-o", Path(name).stem + ".olean", name], timeout=timeout)

        compile_file(folder / "lean/Contract.lean", "Contract.lean")
        if candidate:
            # The candidate can use the public coordinates. The standard is compiled afterwards.
            compile_file(candidate, "Candidate.lean")
        compile_file(folder / "lean/Standard.lean", "Standard.lean")
        header = """import Standard
def checkedPositive : Standard.domain Standard.pass ∧ Standard.row Standard.pass :=
  Standard.accepts_example
def checkedNegative : Standard.domain Standard.fail ∧ ¬ Standard.row Standard.fail :=
  Standard.rejects_example
"""
        names = ["checkedPositive", "checkedNegative", "Standard.domain", "Standard.row"]
        names.extend("Standard." + name for name in re.findall(r"^theorem\s+([\w']+)", standard_text, re.M))
        if candidate:
            shutil.copyfile(row_module, work / "RowCheck.olean")
            if certificate:
                compile_file(certificate, "Judgement.lean")
                header = "import Judgement\n" + header
                definition = ("def submitted : RowCheck.Verdict Standard.domain Standard.row Candidate.row := "
                              "Judgement.verdict\n")
            else:
                definition = AUTO
            header = "import RowCheck\nimport Candidate\n" + header + definition
            names += ["Candidate.row", "submitted", "RowCheck.Difference.refutes"]
        probes = "\n".join(f"#print axioms {name}" for name in names)
        if candidate:
            probes += '\n#eval IO.println ("RESULT " ++ submitted.report)'
        output = run_lean(lean, work, ["--stdin"], header + probes, timeout)
        if candidate and not certificate:
            header, output = refine_unknown(lean, work, header, probes, output, run_lean, timeout)
        audit(output, names)
        if candidate:
            matches = re.findall(r"^RESULT (row-equivalent|row-different|unknown)\b(.*)$", output, re.M)
            if len(matches) != 1:
                raise ValueError("Missing or ambiguous verdict")
            status = matches[0][0]
            witness = output.split("RESULT row-different ", 1)[1].strip() if status == "row-different" else None
            # Check the displayed outcome in the kernel, including the actual coordinates of a witness.
            outcome = {"row-equivalent": ".equivalent", "unknown": ".unknown"}.get(status)
            if witness is not None:
                field = r"[A-Za-z_]\w*\s*:=\s*(?:-?\d+|\(-\d+\))"
                if not re.fullmatch(r"\{\s*" + field + r"(?:\s*,\s*" + field + r")*\s*\}", witness):
                    raise ValueError("Unexpected record format for witness")
                outcome = ".different " + witness
            confirmation = header + f"theorem reportedOutcome : submitted.outcome = {outcome} := rfl\n"
            audit(run_lean(lean, work, ["--stdin"], confirmation + "#print axioms reportedOutcome", timeout),
                  ["reportedOutcome"])
        else:
            status, witness = "reference-checked", None
        return dict(problem=pid, status=status, scope=scope, line=line, witness=witness)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--problem", metavar="ID")
    mode.add_argument("--all", action="store_true", help="All registered reference rows and their published reformulations")
    mode.add_argument("--list", action="store_true", help="IDs, source lines and row scopes")
    parser.add_argument("--candidate", type=Path, help="Lean module defining Candidate.row on Contract.Input")
    parser.add_argument("--model-candidate", type=Path,
                        help="Lean model and equivalence certificate for a registered reformulation")
    parser.add_argument("--certificate", type=Path, help="Optional Lean module defining Judgement.verdict")
    parser.add_argument("--reformulations-only", action="store_true",
                        help="Check the published pair of formulations for one problem or all registered pairs")
    parser.add_argument("--lean", default=os.environ.get("LEAN_BIN") or shutil.which("lean"))
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=PROOF_SECONDS, help="Seconds per row compiler invocation")
    parser.add_argument("--registered-only", action="store_true",
                        help="With --all or --list, omit notices about separate Lean replay modules")
    args = parser.parse_args()
    if args.model_candidate and (not args.problem or args.candidate or args.certificate):
        parser.error("Use --model-candidate with --problem, separately from a row candidate")
    if args.registered_only and not (args.all or args.list):
        parser.error("--registered-only applies to --all or --list")
    if args.reformulations_only and (args.list or args.candidate):
        parser.error("--reformulations-only applies to published pairs; select --problem or --all")
    if (args.candidate and not args.problem) or (args.certificate and not args.candidate):
        parser.error("Use --candidate with --problem and --certificate with --candidate")
    dirs, digests = problem_dirs()
    replay = ROOT / "tools/external_checkers/formulation/modeling_replay"
    topics = sorted(p.stem for p in (replay / "topics").glob("P*.lean"))
    if args.problem in topics:
        parser.error(f"{args.problem} uses {replay / 'replay.py'} {args.problem} --mathlib PATH")
    if topics and not args.problem and not args.registered_only and not args.reformulations_only:
        print(f"Separate Lean proofs ({replay / 'replay.py'} ID --mathlib PATH): {topics}", file=sys.stderr)
    if args.list:
        for pid, folder in sorted(dirs.items()):
            scope, line = scope_and_line((folder / "lean/Standard.lean").read_text(encoding="utf-8"))
            print(f"{pid}  L{line}  {scope}")
        return
    if args.problem and args.problem not in dirs:
        parser.error(f"Unknown problem ID {args.problem}")
    if not args.lean or args.jobs < 1 or args.timeout < 1:
        parser.error("Lean 4.8.0, a positive timeout and at least one worker are required")
    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    version = run_lean(lean, HERE, ["--version"])
    if "version 4.8.0," not in version:
        raise ValueError(f"Expected Lean 4.8.0, got {version.strip()}")
    ids = [args.problem] if args.problem else sorted(dirs)
    registry = reformulations.load_registry(dirs, digests)
    pairs = registry["problems"]
    if args.model_candidate and args.problem not in pairs:
        parser.error(f"No published reformulation registered for {args.problem}")
    if args.reformulations_only:
        ids = [pid for pid in ids if pid in pairs]
        if not ids:
            parser.error("No published reformulation pair registered for this selection")
    with tempfile.TemporaryDirectory(prefix="rco-rows-") as temporary:
        work = Path(temporary)
        shutil.copyfile(HERE / "RowCheck.lean", work / "RowCheck.lean")
        run_lean(lean, work, ["-o", "RowCheck.olean", "RowCheck.lean"])
        if not args.candidate and any(pid in pairs for pid in ids):
            reformulations.compile_shared(lean, work, registry, source_digest, run_lean, audit, args.timeout)
        def check(pid, candidate=args.candidate, certificate=args.certificate):
            try:
                result = {"problem": pid}
                if not args.reformulations_only:
                    result = check_one(pid, dirs[pid], digests, lean, work / "RowCheck.olean",
                                       candidate, certificate, args.timeout)
                if candidate is None and pid in pairs:
                    key = "candidate_reformulation" if args.model_candidate else "published_reformulation"
                    result[key] = reformulations.check(
                        lean, dirs[pid], pairs[pid], work, source_digest, run_lean, audit, args.timeout,
                        candidate=args.model_candidate)
                return result
            except (ValueError, OSError, subprocess.TimeoutExpired) as error:
                raise ValueError(f"{pid}: {error}") from error

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(check, ids))
        for result in results:
            print(json.dumps(result, ensure_ascii=False))
        noun = "published reformulation(s)" if args.reformulations_only else "problem row(s)"
        print(f"{len(results)} {noun} checked.", file=sys.stderr)


if __name__ == "__main__":
    if os.name == "nt" and not sys.stdout.isatty():
        sys.stdout.reconfigure(encoding="utf-8")
    try:
        main()
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        sys.exit(f"Check incomplete.\n{error}")
