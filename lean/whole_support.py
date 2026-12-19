"""Shared compiler and source checks for the whole-model referee."""
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

if __package__:
    from .proof_limits import LEAN_OPTIONS, timeout_seconds
else:
    from proof_limits import LEAN_OPTIONS, timeout_seconds

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def problem_dirs():
    """Keep the reviewed whole-model scope separate from the row registry."""
    index = json.loads((ROOT / "tools/generators/problem_index.json").read_bytes())
    pins = json.loads((HERE / "whole/sources.json").read_bytes())
    missing = sorted(pins.keys() - index.keys())
    if missing:
        raise ValueError(f"Missing problem IDs in the benchmark index: {missing}")
    dirs = {pid: ROOT / index[pid] for pid in pins}
    if not dirs or len(set(dirs.values())) != len(dirs):
        raise ValueError("Missing or duplicate whole-model problem folders")
    return dirs


def source_digest(data):
    return hashlib.sha256(data.replace(b"\r\n", b"\n")).hexdigest()


def audit(output, names):
    for name in names:
        pattern = re.escape(f"'{name}'") + r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        results = re.findall(pattern, output)
        if len(results) != 1:
            raise ValueError(f"Missing or ambiguous axiom audit for {name}")
        used = {a.strip() for a in results[0].split(",") if a.strip()}
        if used - ALLOWED_AXIOMS:
            raise ValueError(f"{name} depends on {sorted(used - ALLOWED_AXIOMS)}")


@dataclass(frozen=True)
class LeanWithImports:
    executable: str
    libraries: tuple


def run_lean(lean, work, args, source=None, timeout=None):
    paths = [str(work)]
    if isinstance(lean, LeanWithImports):
        paths.extend(map(str, lean.libraries))
        lean = lean.executable
    result = subprocess.run([lean, *LEAN_OPTIONS, *args], cwd=work, input=source, capture_output=True,
                            env=dict(os.environ, LEAN_PATH=os.pathsep.join(paths), ELAN_TOOLCHAIN="leanprover/lean4:v4.8.0"),
                            encoding="utf-8", timeout=timeout_seconds(timeout))
    output = result.stdout + result.stderr
    if result.returncode or re.search(r"(?m)^.*:\d+:\d+: warning:", output):
        raise ValueError(output.strip() or f"Lean exited with {result.returncode}")
    return output
