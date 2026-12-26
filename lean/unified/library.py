import sys, json, os, re, time, subprocess, hashlib, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from functools import lru_cache
import proof_limits
from .late_adapter import _read

ROOT = Path(__file__).resolve().parent
ALLOWED = {"Quot.sound", "Classical.choice", "propext"}
INDEX = "17b2fdc332b03a14657340482395f1a76b3b2a8ba1234f850cb1fd297c07892b"


@lru_cache(maxsize=1)
def _index():
    return json.loads(_read(ROOT / "library_index.json", INDEX))


def plans():
    return [ROOT / name for name in _index()]


def load(file):
    expected = _index().get(file.relative_to(ROOT).as_posix())
    if not expected:
        raise ValueError("Unregistered proof group")
    spec = json.loads(_read(file, expected))
    if spec["problem"] != file.parent.name or spec["round"] != file.parent.parent.name:
        raise ValueError("Bad proof location")
    if not spec["targets"] or not set(spec["targets"]) <= set(spec["modules"]):
        raise ValueError("No theorem targets")
    for name in spec["modules"]:
        if not re.fullmatch(r"[A-Za-z]\w*\.lean", name):
            raise ValueError("Invalid module")
        data = _read(file.parent / name, spec["hashes"][name])
        if hashlib.sha256(data).hexdigest() != spec["hashes"][name]:
            raise ValueError("Proof source digest mismatch: " + name)
        if re.search(
            rb"(?m)^\s*(?:axiom|sorry|admit|unsafe)\b|sorryAx|native_decide|#eval|run_cmd", data
        ):
            raise ValueError("Forbidden command in " + name)
    return spec


def audit(text, targets):
    if "sorryAx" in text or "declaration uses 'sorry'" in text or "error:" in text:
        raise ValueError("Kernel error or incomplete term")
    seen = set()
    for name, parts in re.findall(
        r"(?m)^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text
    ):
        if set(re.findall(r"[\w.]+", parts)) - ALLOWED:
            raise ValueError("Unaudited dependency: " + name)
        seen.add(name)
    missing = set(targets) - seen
    if missing:
        raise ValueError("Not checked: " + ", ".join(sorted(missing))[:300])
    return len(seen)


def replay(file, lean, libraries):
    """Only the trusted local library is executable. No user Lean files, paths or verdicts."""
    start = time.monotonic()
    r = dict(
        problem=file.parent.name,
        round=file.parent.parent.name,
        verified=False,
        scope="fixed-lemmas-only",
        submission_verdict=False,
    )
    try:
        with proof_limits.proof_window(), tempfile.TemporaryDirectory(prefix="model-lemmas-") as d:
            plan = load(file)
            env = dict(
                os.environ,
                LEAN_PATH=os.pathsep.join([d, *libraries]),
                LEAN_NUM_THREADS="1",
                OMP_NUM_THREADS="1",
            )
            r.update(plan_sha256=_index()[file.relative_to(ROOT).as_posix()], audited={})
            for name in plan["modules"]:
                proof_limits.mark_phase("library-" + name)
                data = _read(file.parent / name, plan["hashes"][name])
                if hashlib.sha256(data).hexdigest() != plan["hashes"][name]:
                    raise ValueError("Changed during read")
                Path(d, name).write_bytes(data)
                result = subprocess.run(
                    [
                        lean,
                        *proof_limits.LEAN_OPTIONS,
                        "-Dlinter.unusedVariables=false",
                        "-o",
                        name[:-5] + ".olean",
                        name,
                    ],
                    cwd=d,
                    env=env,
                    capture_output=True,
                    text=True,
                    encoding="utf8",
                    timeout=proof_limits.timeout_seconds(),
                )
                log = result.stdout + result.stderr
                if result.returncode:
                    raise ValueError(name + " " + log[:700])
                names = plan["targets"].get(name, [])
                audit(log, names)
                if names:
                    r["audited"][name] = names
            if proof_limits.expired():
                raise subprocess.TimeoutExpired("lean", 3600)
            r["verified"] = True
    except (ValueError, KeyError, OSError, subprocess.TimeoutExpired) as e:
        r.update(error=str(e)[:750])
    r["seconds"] = round(time.monotonic() - start, 3)
    return r


def run(selection, pid, lean, jobs):
    from whole import basis

    items = [
        f
        for f in plans()
        if (selection == "all" or f.parent.parent.name == selection)
        and (not pid or f.parent.name == pid)
    ]
    if not items:
        raise ValueError("No matching specialized modules")
    if not lean or "version 4.8.0," not in subprocess.check_output(
        [lean, "--version"], text=True, timeout=15
    ):
        raise ValueError("Lean 4.8.0 required")
    libs = [str(p) for p in basis.pilot.grade.p0411_mathlib_paths()]

    def test(f):
        rec = replay(f, lean, libs)
        print(
            rec["round"],
            rec["problem"],
            "verified" if rec["verified"] else "failed",
            rec.get("error", "")[:96].replace("\n", " "),
            file=sys.stderr,
            flush=True,
        )
        return rec

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        reports = list(pool.map(test, items))
    return dict(
        criterion="trusted-proof-library",
        scope="fixed-lemmas-only",
        plans=len(reports),
        verified=sum(x["verified"] for x in reports),
        results=reports,
    )
