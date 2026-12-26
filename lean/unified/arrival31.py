"""The first-sale recursion must agree with the entire marked arrival process."""

from hashlib import sha256
from pathlib import Path
import subprocess

import proof_limits
from whole import basis
from . import r20_evidence


ROOT = Path(__file__).with_name("arrival31")
# These are source modules, never a trusted cache of compiled candidate results.
MODULES = ("Clock", "Recover", "Reverse", "Thin", "Renew", "Hazard", "Gamma31",
           "GammaBridge", "MarkKernel", "Marks", "Final491")
TARGETS = ["Live491.policyGraph", "Live491.mark_split", "Live491.firstHit", "Live491.complete"]


def source():
    """Assemble one proof against the current Submission in dependency order."""
    root = r20_evidence.late._BASE / "r20_probes/default491.lean"
    start = r20_evidence.late._read(root, r20_evidence._EXPOSURE).decode("utf8")
    units = [("Start", start)] + [
        (name, (ROOT / f"{name}.lean").read_text(encoding="utf-8-sig")) for name in MODULES
    ]
    imports = []
    bodies = []
    provided = set()
    for name, text in units:
        body = []
        for line in text.splitlines():
            if line.startswith("import "):
                dependency = line.split()[1]
                if dependency in provided:
                    continue
                if dependency not in {"Submission", "PlanGraph", "Mathlib"} and not dependency.startswith("Mathlib."):
                    raise ValueError(f"Unexpected dependency {dependency}")
                if line not in imports:
                    imports.append(line)
            else:
                body.append(line)
        bodies.extend([f"section {name}Proof", *body, f"end {name}Proof"])
        provided.add(name)
    return "\n".join([*imports, *bodies, ""])


def check_ready(pid, work, compiler, interface):
    if (pid != "P0491" or interface[0] != "WholeReference" or
            interface[-1] != {"fixed": "WholeReference.model p"} or proof_limits.expired()):
        return None
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(600):
            proof_limits.mark_phase("marked-arrival-renewal")
            if not isinstance(compiler, basis.rows.LeanWithImports):
                compiler = basis.with_mathlib(compiler)
            src = source()
            log = basis.rows.run_lean(compiler, work, ["--stdin"], src)
            basis.rows.audit(log, TARGETS)
            if proof_limits.expired():
                return None
            result = dict(
                status="equivalent", criterion="PlanGraph.Equivalent", scope="reference-only",
                theorems=TARGETS.copy(), source_sha256=sha256(src.encode()).hexdigest(),
                audit_sha256=sha256(log.encode()).hexdigest(),
                compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
                reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest(),
            )
    except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)
    return dict(problem=pid, stage="lean", whole="equivalent", business_status="equivalent",
                proof_route="marked-arrival-renewal", scope="reference-only",
                certificate="universal-whole-equivalence", effective_check={"fixed": result})
