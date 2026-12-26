"""Audit numeric, as opposed to unconstrained operator, model equivalence."""
from hashlib import sha256
from pathlib import Path
import re

from whole import basis, formula19
from . import real31
from .r10lib import arithmetic


TARGETS = ("Real36.completeOfGraph", "Real36.naturalDomain", "Real36.allModels")
PIN = "fa97efe8a9e06c1d52d3c957fca7e855d14f671c586bfa54af0af10dff29ab59"


def _digest(code):
    return sha256(code.encode("utf8")).hexdigest()


def supported():
    # Only scalar contracts with reviewed real/integral decision domains.
    return set(real31._PARAMS).intersection(arithmetic.dims)


def source(pid):
    if pid not in supported():
        raise ValueError("Unreviewed scalar domain")
    gate = Path(__file__).with_suffix(".lean").read_text(encoding="utf8")
    if _digest(gate) != PIN:
        raise ValueError("Changed numeric-domain theorem")
    return arithmetic.proof(pid) + "\n" + gate.replace("DIMS", arithmetic.dims[pid])


def binding(pid, work, base):
    """Bind both the emitted submission and its live coordinate adapter."""
    aligned = (work / "Submitted.lean").is_file()
    compiled = "Submitted.lean" if aligned else "Candidate.lean"
    return dict(problem=pid, aligned=aligned, compiled_submission_sha256=sha256(
                    (work / compiled).read_bytes()).hexdigest(),
                adapter_sha256=sha256((work / "Candidate.lean").read_bytes()).hexdigest(),
                submission_sha256=base["submission_sha256"],
                normalized_sha256=base["normalized_sha256"],
                reference_digests=dict(base["reference_digests"]),
                obligation="Real36.Complete", gate_sha256=PIN)


def _hash(h):
    return isinstance(h, str) and re.fullmatch("[0-9a-f]{64}", h) is not None


def certified(r):
    """Require two separate live proofs, preserving the raw graph counterexample."""
    pid = r.get("problem")
    if (pid not in supported() or r.get("stage") != "lean" or r.get("interface") != "default"
            or r.get("criterion") != "lean-plan-1" or r.get("variants") is not None):
        return False
    proof = r.get("real_specialization") or {}
    direct = r.get("real_graph") or {}
    if (proof != r.get("effective_check", {}).get("fixed") or proof.get("problem") != pid
            or proof.get("criterion") != "PlanGraph.Equivalent"
            or proof.get("status") != "equivalent-real"
            or proof.get("obligation") != "Real36.Complete" or proof.get("gate_sha256") != PIN
            or not isinstance(proof.get("aligned"), bool)
            or proof.get("theorems") != ["sum_standard", "ordered", "effective", *TARGETS]
            or direct.get("status") != "equivalent" or direct.get("criterion") != "PlanGraph.Equivalent"
            or direct.get("reference") != "RealGraph31.reference"
            or direct.get("submitted") != "RealGraph31.candidate"
            or direct.get("theorems") != ["RealGraph31.allInputs"]
            or r.get("arithmetic_certificate", {}).get("hypotheses") != formula19.law_names(pid)):
        return False
    for key in ("submission_sha256", "normalized_sha256"):
        if not _hash(r.get(key)) or proof.get(key) != r[key]:
            return False
    if (not all(_hash(proof.get(k)) for k in ("candidate_proof_sha256", "log_sha256",
                                              "compiled_submission_sha256", "adapter_sha256"))
            or not _hash(r.get("judge_log_sha256")) or not _hash(direct.get("log_sha256"))
            or proof["candidate_proof_sha256"] != r.get("judge_sha256")
            or (not proof["aligned"] and proof["compiled_submission_sha256"] != proof["adapter_sha256"])):
        return False
    try:
        pins = basis.pilot.grade.reference_pins(pid)
        return (pins == r.get("reference_digests") == proof.get("reference_digests")
                and proof.get("source_sha256") == _digest(source(pid))
                and direct.get("source_sha256") == _digest(real31.numeric(pid, proof["aligned"])))
    except (ValueError, RuntimeError, OSError, KeyError):
        return False
