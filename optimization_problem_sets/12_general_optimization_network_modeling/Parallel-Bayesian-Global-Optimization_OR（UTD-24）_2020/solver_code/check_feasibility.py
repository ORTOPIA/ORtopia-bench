"""Check a submitted solution for P0537. The default input is the registered large case."""
import argparse
import contextlib
import hashlib
import io
import json
import os
import sys
import tempfile
from pathlib import Path

PID = "P0537"
ROOT = Path(__file__).resolve().parents[1]
CASES = {'H001': ('data_instances/large/H001/instance.json', 'b0593064c89f1c6574d5af12e475718f7e021b9458f0b3e1092b96d17da46b05'), 'I001': ('data_instances/small/I001/instance.json', 'a9a1633c24aaf058fb5d31f16de1251897a1211627b104cc86e78098957048c7'), 'I004': ('data_instances/medium/I004/instance.json', '62eea3067dc70e77d590c344dc608427d9d5f8f30c3dd14cc853430b423d2ddc')}
DEFAULT = "H001"
ARRAY_SHA256 = '37c9b9cbacb896b402268896c5ea5a49159378fa6d54fd25702c4eb1feaa86a2'


def digest(file):
    h = hashlib.sha256()
    with file.open("rb") as stream:
        for block in iter(lambda: stream.read(4194304), b""):
            h.update(block)
    return h.hexdigest()



def verify_array(instance, scratch):
    archive = instance.with_name("data.npz")
    if digest(archive) != ARRAY_SHA256:
        raise ValueError("Expected the original registered data.npz next to the input")

def unpack_public(solution, instance, scratch):
    # The repository wraps submitted arrays in a JSON envelope with input hashes.
    # Never trust cached status or objective fields for the verdict.
    if solution.stat().st_size > 256 * 1024**2:
        return solution
    with solution.open("rb") as stream:
        if b'"array_sha256"' not in stream.read(1024):
            return solution
    def unique(pairs):
        values = dict(pairs)
        if len(values) != len(pairs):
            raise ValueError("Duplicate JSON property")
        return values
    packet = json.loads(solution.read_bytes(), object_pairs_hook=unique)
    if not isinstance(packet, dict) or "array_sha256" not in packet:
        return solution
    if packet.get("instance_sha256") != CASES[DEFAULT][1] or packet["array_sha256"] != ARRAY_SHA256:
        raise ValueError("Submitted input identity mismatch")
    allowed = set(['instance_sha256', 'array_sha256', 'objective_sense', 'status', 'objective_value', 'npz_base64', 'objective_scope', 'objective_exact'])
    if packet.keys() - allowed:
        raise ValueError("Unexpected submission fields")
    from public_candidate import normalize
    candidate = normalize(packet, instance, scratch)
    target = scratch / "candidate.json"
    target.write_text(json.dumps(candidate, allow_nan=False), encoding="utf-8")
    return target

def evaluate(instance, solution, scratch):
    if not instance.is_file() or not solution.is_file():
        raise FileNotFoundError("Both instance and solution files are required.")
    fingerprint = digest(instance)
    if fingerprint not in {row[1] for row in CASES.values()}:
        return dict(passed=None, category="input_mismatch",
                    reason="Use --instance-file with the original registered input. "
                           "A modified or redacted instance cannot be verified.",
                    expected_sha256=CASES[DEFAULT][1], actual_sha256=fingerprint)
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    if fingerprint != CASES[DEFAULT][1]:
        from native_entry import check
        return check(PID, instance, solution, scratch)
    verify_array(instance, scratch)
    solution = unpack_public(solution, instance, scratch)
    from replay import check
    return check(PID, instance, solution, scratch)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--problem", choices=[PID], default=PID)
    parser.add_argument("--case", choices=sorted(CASES))
    parser.add_argument("--instance-file", "--instance", type=Path,
                        help="Registered instance JSON. Defaults to the bundled case.")
    parser.add_argument("--solution", required=True, type=Path, help="Candidate solution JSON")
    parser.add_argument("--output", type=Path, help="Optional new JSON report file")
    args = parser.parse_args()
    instance = (args.instance_file or ROOT / CASES[args.case or DEFAULT][0]).resolve()
    solution = args.solution.resolve()
    if args.case and args.instance_file and instance.is_file() and digest(instance) != CASES[args.case][1]:
        parser.error("The selected case and input file do not match.")
    try:
        with tempfile.TemporaryDirectory(prefix="feasibility-") as directory:
            previous = Path.cwd()
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    os.chdir(directory)
                    report = evaluate(instance, solution, Path(directory))
            finally:
                os.chdir(previous)
        if not isinstance(report, dict) or type(report.get("passed")) not in (bool, type(None)):
            raise RuntimeError("The checker returned no feasibility decision.")
        report.setdefault("problem_id", PID)
        if report.get("check_completed") is False and report.get("state") == "check_error":
            report["passed"] = None
        text = json.dumps(report, allow_nan=False, default=convert)
    except (Exception, SystemExit) as exc:
        category = getattr(exc, "category", "check_error")
        report = dict(passed=False if category == "format_error" else None,
                      category=category, problem_id=PID, reason=f"{type(exc).__name__}: {str(exc)[:700]}")
        text = json.dumps(report)
    if args.output:
        with args.output.open("x", encoding="utf-8") as handle:
            handle.write(text + "\n")
    print(text)
    return 2 if report["passed"] is None else int(not report["passed"])


def convert(value):
    if hasattr(value, "tolist"):
        return value.tolist()
    if isinstance(value, Path):
        return str(value)
    raise TypeError(type(value).__name__)


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    raise SystemExit(main())

