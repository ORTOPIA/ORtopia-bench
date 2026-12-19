"""Check a submitted solution for P0453. The default input is the registered large case."""
import argparse
import contextlib
import hashlib
import io
import json
import os
import sys
import tempfile
from pathlib import Path

PID = "P0453"
ROOT = Path(__file__).resolve().parents[1]
CASES = {'H001': ('data_instances/large/H001/instance.json', '91a187b485c67452738dddbb0d6dd78376a11daea6aee665cd5eaf4b6b21147e')}
DEFAULT = "H001"
ARRAY_SHA256 = '9cb72e07df72ed6d6d2f1db36dbb4ea44b5247a55101be1ac4ff954574f7f2fc'


def digest(file):
    h = hashlib.sha256()
    with file.open("rb") as stream:
        for block in iter(lambda: stream.read(4194304), b""):
            h.update(block)
    return h.hexdigest()



def verify_array(instance, scratch):
    archive = instance.with_name("data.npz")
    if not archive.is_file():
        import shutil
        meta = json.loads(archive.with_name("data.npz.parts.json").read_bytes())
        if meta.get("sha256") != ARRAY_SHA256 or not meta.get("parts"):
            raise ValueError("Wrong array manifest")
        archive = scratch / "data.npz"
        with archive.open("xb") as handle:
            for index, entry in enumerate(meta["parts"], 1):
                name = f"data.npz.part{index:04d}"
                if entry.get("name") != name:
                    raise ValueError("Missing or out-of-order data fragment")
                with instance.with_name(name).open("rb") as part:
                    shutil.copyfileobj(part, handle, length=4194304)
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
    allowed = set(['instance_sha256', 'array_sha256', 'objective_sense', 'status', 'objective_value', 'objective_interval', 'npz_base64'])
    if packet.keys() - allowed:
        raise ValueError("Unexpected submission fields")
    candidate = {"npz_base64": packet["npz_base64"]}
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

