"""Supplemental infeasibility is a separate result, never a strict score."""
from .supplement import digest, proof_limits, basis
from pathlib import Path
import subprocess
PIN = "84a084e57286ebb0cdbdda4e5cce88da94d6e8354af12377eae72c2964b52a76"
FILE = Path(__file__).with_name("WorkloadFeasibility.lean")
CLOSE = """
theorem auditEmpty485 :
    ∀ (p : _root_.WholeReference.Parameter) (d : _root_.WholeReference.Input p),
      (_root_.WholeReference.model p).accepts d →
      ∀ x : (_root_.submitted p).Raw d, ¬ (_root_.submitted p).feasible d x :=
  _root_.submitted_infeasible
#print axioms auditEmpty485
"""

def inspect(work, compiler, receipt):
    if (receipt.get("problem") != "P0485" or receipt.get("whole") != "unknown"
            or receipt.get("stage") != "lean" or proof_limits.expired()
            or proof_limits.timeout_seconds() < 12):
        return
    phase = proof_limits.current_phase()
    try:
        src = FILE.read_bytes()
        if digest(src) != PIN:
            return
        if not isinstance(compiler, basis.rows.LeanWithImports):
            compiler = basis.with_mathlib(compiler)
        source = src.decode("utf8") + CLOSE
        names = ["auditEmpty485", "refutation_iff_reference_run", "WorkloadWitness.refutation_of_reflected_driver", "refutation_iff_standard_driver"]
        proof_limits.mark_phase("submission-infeasibility")
        with proof_limits.attempt_window(min(150,proof_limits.timeout_seconds()-6)):
            log = basis.rows.run_lean(compiler,work,["-Dlinter.unusedVariables=false","-DmaxRecDepth=4500","--stdin"],source)
            basis.rows.audit(log, names)
        receipt["submission_infeasibility"] = dict(status="proved",
            criterion="no feasible submitted decision at any reference-admissible input",
            strict_verdict=False, certifies_manuscript=False, theorems=names,
            missing_for_refutation="existence of the standard Brownian driver with the specified finite-dimensional characteristic functions",
            module_sha256=PIN,gate_sha256=digest(source.encode()),audit_sha256=digest(log.encode()),
            compiled_submission_sha256=digest((work/"Submission.lean").read_bytes()),
            reference_sha256=digest((work/"WholeReference.lean").read_bytes()))
    except (ValueError, RuntimeError, OSError, subprocess.TimeoutExpired):
        return
    finally:
        proof_limits.mark_phase(phase)
