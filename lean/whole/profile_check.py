"""Rebuild registered, versioned source comparisons without modifying public scores.

Profiles are trusted code in this checkout. Only byte-bound input snapshots, never
precompiled artifacts or new tactic text supplied in a submission, enter Lean.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import re
import tempfile
import subprocess
import time

from . import basis, general_kernel
from proof_limits import proof_window

PROFILES = Path(__file__).with_name("source_profiles")
MODULES = ("SelectedModel.lean", "WholeReference.lean", "InputContract.lean", "Submission.lean")


def digest(data):
    return sha256(data).hexdigest()


COMPLETE = "whole-plan-comparison-2"


def registry(complete=False):
    folder = PROFILES / "complete" if complete else PROFILES
    book = json.loads((folder / "registry.json").read_bytes())
    if (book.get("edition") == COMPLETE) != complete:
        raise ValueError("Unexpected comparison edition")
    return book


def compose(base, extension):
    # The earlier proof is byte-bound in its entirety. Any extra imports in
    # the continuation have to precede both sets of declarations in Lean.
    lines = extension.splitlines(keepends=True)
    imports = b"".join(line for line in lines if line.startswith(b"import "))
    rest = b"".join(line for line in lines if not line.startswith(b"import "))
    return imports + base + b"\n" + rest


def bound(path, expected, *, text=False):
    raw = path.read_bytes()
    if text:
        raw = raw.replace(b"\r\n", b"\n")
    if digest(raw) != expected:
        raise ValueError("Changed profile input: " + path.name)
    return raw


def theorem_names(data):
    names = re.findall(r"(?m)^#print axioms ([\w.]+)\s*$", data.decode())
    if not names or len(names) != len(set(names)):
        raise ValueError("Missing or ambiguous declaration audit")
    return names


def validate(pid, folder, book, model=None, draft=None):
    if not re.fullmatch(r"P[0-9]{4}", pid) or pid not in book["problems"]:
        raise ValueError("No registered source profile for " + pid)
    spec = book["problems"][pid]
    root = Path(folder) / pid
    if model is not None:
        bound(Path(model), spec["ast"])
    if draft is not None:
        bound(Path(draft), spec["draft"])
    bound(root / "model.json", spec["ast"])
    complete = book.get("edition") == COMPLETE
    directory = PROFILES / "complete" if complete else PROFILES
    ext = bound(directory / (pid + ".lean"), spec["extension"], text=True)
    base = (b"" if complete and spec["base"] is None else
            bound(root / "Base.lean", spec["base"], text=True))
    modules = spec["modules"]
    if "WholeReference.lean" not in modules or set(modules) - set(MODULES):
        raise ValueError("Unexpected reference module")
    if (complete or b"import Submission" in base) and "Submission.lean" not in modules:
        raise ValueError("Missing submission definition")
    # These hashes bind archived bytes (some R20 references use CRLF).
    parts = [(name, bound(root / name, modules[name]))
             for name in MODULES if name in modules]
    core = [(f.name, bound(f, book["core"][f.name], text=True)) for f in general_kernel.CORE]
    proof = compose(base, ext) if complete else base + b"\n" + ext
    if digest(proof) != spec["combined"] or theorem_names(ext) != spec["extension_theorems"]:
        raise ValueError("Profile and theorem manifest disagree")
    if complete and spec["separation"] not in spec["extension_theorems"]:
        raise ValueError("Missing audited whole-plan separation")
    return core + parts, proof, theorem_names(proof)


def check(pid, folder, book, compiler, model=None, draft=None):
    start = time.monotonic()
    receipt = {"problem": pid, "scoring": False, "stage": "source-profile",
               "status": "error", "criterion": book.get("edition", "versioned-source-comparison-1")}
    try:
        files, proof, names = validate(pid, folder, book, model, draft)
        spec = book["problems"][pid]
        with proof_window(), tempfile.TemporaryDirectory(prefix="source-" + pid + "-") as tmp:
            work = Path(tmp)
            version = basis.rows.run_lean(compiler, work, ["--version"]).strip()
            if version != book["lean"]:
                raise ValueError("Profile requires " + book["lean"])
            for key, data in files:
                (work / key).write_bytes(data)
                basis.rows.run_lean(compiler, work, ["-j1", "-o", Path(key).stem + ".olean", key])
            log = basis.rows.run_lean(compiler, work, ["-j1", "--stdin"], proof.decode())
            if "sorryAx" in log or "declaration uses 'sorry'" in log:
                raise ValueError("Unproved declaration in source profile")
            basis.rows.audit(log, names)
        receipt.update(
            status="verified", lean=version, binding=spec, audit_sha256=digest(log.encode()),
            audited_theorems=names, original_checked=draft is not None,
            modules={name:digest(data) for name, data in files},
        )
    except (ValueError, OSError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError) as exc:
        message = str(exc)
        diagnostics = [line for line in message.splitlines() if "depends on axioms:" not in line]
        receipt["error"] = ("\n".join(diagnostics) or message)[:3800]
    receipt["elapsed_seconds"] = round(time.monotonic() - start, 3)
    return receipt


def run(folder, lean, pid=None, model=None, draft=None, jobs=1, *, complete=False):
    drafts = complete and pid is None and draft is not None and Path(draft).is_dir()
    if not lean or jobs < 1 or (pid is None and (model is not None or (draft is not None and not drafts))):
        raise ValueError("Choose a Lean compiler, positive worker count and one ID for a model or draft")
    book = registry(complete)
    ids = [pid] if pid else sorted(book["problems"])
    compiler = basis.with_mathlib(lean)
    def one(p):
        original = Path(draft) / (p + ".txt") if drafts else draft
        return check(p, folder, book, compiler, model, original)

    with ThreadPoolExecutor(max_workers=min(len(ids), jobs)) as pool:
        results = list(pool.map(one, ids))
    return {"scoring": False, "verified": sum(r["status"] == "verified" for r in results),
            "total": len(results), "results": results}
