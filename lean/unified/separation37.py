"""Prove a strict separation on the active model, independently of restricted agreement."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

import proof_limits
from whole import basis


_BEGIN = """
namespace Separation37
theorem verified :
    ∃ p : WholeReference.Parameter,
      separates (WholeReference.model p) (_root_.submitted p) := by
"""
_END = """
end Separation37
"""
_BINDINGS = {
    "P0009": """  obtain ⟨hd,⟨x,hx,v⟩,low,sa,sb,lt⟩ :=
    Domain37.separation 1 (by norm_num)
  exact ⟨Domain37.scenario,sa,sb,Domain37.instance9 1,hd,
    Or.inl ⟨x,hx,-1,0,v.le,lt,low⟩⟩""",
    "P0123": """  obtain ⟨d,hd,_,_,_,yes,no⟩ := Domain37.separation
  refine ⟨Domain37.k,rfl,rfl,d,hd,Or.inr ?_⟩
  exact emptySide yes no""",
    "P0360": """  obtain ⟨hd,yes,no⟩ := Domain37.separation
  refine ⟨Domain37.fleet,rfl,rfl,Domain37.instance37,hd,Or.inr ?_⟩
  exact emptySide yes no""",
    "P0412": """  obtain ⟨hd,⟨x,hx,v⟩,low,sa,sb,lt⟩ := Domain37.separation
  exact ⟨Domain37.railP,sa,sb,Domain37.instance412,hd,
    Or.inl ⟨x,hx,3/2,5/2,v.le,lt,low⟩⟩""",
}

_PINS = {
    "Conclusion": "8ca45cab73bc7d676585f665e78506de2540eadb8c4d49d7b77e263b986cbb22",
    "P0009": "da7b6eb20220df931923da1ff892acf3ede4cb048019e28d8a1a1db60560cf46",
    "P0123": "019cebadc321bd6665ba20937fed793af8ed279da009182a1162aeb5e0b3cbd8",
    "P0360": "900a8bdc27bda9e41d3a51939aaed16af6d9f36332c8f3f23b9ac2b5bcbb23f6",
    "P0412": "8d27e55ce00f1742aa079ecf2e0d893a6f8fc53b34dd4cf8ff8cf45a3229119b",
    "Separation": "dced07bfda4924b46a09dfb904110208c633498aa3113dcae08d8555b5c91d49"
}
_THEOREM = "Separation37.noReformulation"
_PROBES = {
    "P0009": ("same-input-strict-bound", "Signed activation charge: attained minima -1 and 0."),
    "P0123": ("same-input-feasibility", "A reverse service allows a feasible submission on an infeasible reference timetable."),
    "P0360": ("same-input-feasibility", "A time-reversing run is feasible only in the submitted model."),
    "P0412": ("same-input-strict-bound", "Coincident events: reference cost 3/2, submitted lower bound 5/2."),
}


def supported():
    return frozenset(_BINDINGS)


def _digest(text):
    return sha256(text.encode()).hexdigest()


def gate(pid):
    """Bind each witness to one common proposition over the actual compiled pair."""
    def read(name):
        src = (Path(__file__).with_name("domain37") / (name + ".lean")).read_text(encoding="utf8")
        if _digest(src) != _PINS[name]:
            raise ValueError("Changed separation proof")
        return src

    link = _BEGIN + _BINDINGS[pid] + _END
    src = "\n".join((read("Separation"), read(pid), link, read("Conclusion")))
    names = re.findall(r"(?m)^#print axioms (\S+)$", src)
    required = {"Domain37.separation", "Separation37.verified", "Separation37.identitySafe",
                "Separation37.differentGraph", _THEOREM}
    if not required.issubset(names) or len(names) != len(set(names)):
        raise ValueError("Incomplete separation audit")
    return src, names


def _binding(pid, check, src, names):
    return dict(theorem=_THEOREM, theorems=names, audited=True,
                criterion=_PROBES[pid][0], source_sha256=_digest(src),
                compiled_submission_sha256=check["compiled_submission_sha256"],
                reference_sha256=check["reference_sha256"],
                repair_sha256=check["module_sha256"]["Repair"],
                repair_log_sha256=check["log_sha256"]["Repair"])


def prove(pid, compiler, root, check):
    """The optional probe must never invalidate the existing scoped theorem."""
    if pid not in _BINDINGS or proof_limits.expired():
        return None
    phase = proof_limits.current_phase()
    try:
        proof_limits.mark_phase("semantic-separation")
        src, names = gate(pid)
        log = basis.rows.run_lean(compiler, root, ["-Dlinter.unusedVariables=false", "--stdin"], src)
        if proof_limits.expired() or "sorryAx" in log or "declaration uses 'sorry'" in log:
            return None
        basis.rows.audit(log, names)
        return dict(_binding(pid, check, src, names), log_sha256=_digest(log))
    except (OSError, RuntimeError, ValueError, KeyError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)


def classify(pid, check, restricted):
    """Called only after checking the live pair and the entire Repair import chain."""
    proof = check.get("separation_proof")
    if not isinstance(proof, dict) or pid not in _BINDINGS or restricted.get("scope") != "restricted-domain":
        return None
    try:
        expected = _binding(pid, check, *gate(pid))
    except (OSError, ValueError, KeyError):
        return None
    if (not re.fullmatch("[0-9a-f]{64}", str(proof.get("log_sha256", "")))
            or any(proof.get(k) != v for k, v in expected.items())):
        return None
    return dict(certified=False, refuted=True, scope="full-reference-domain",
                criterion=expected["criterion"], theorem=_THEOREM,
                evidence="semantic_check.separation_proof", witness=_PROBES[pid][1],
                restricted_equivalence=restricted)


_SIGNED_DIGEST = "7342fcd13e3d0b7d0a308a2a1d054b9f1f92a71adf7103bf1c9e36fd4daee7e8"


def signed_source():
    """Use the recurrence library without the more restrictive transfer lemma."""
    from . import semantic32
    prefix, sep, _ = semantic32._chain("P0009")["Proof"].decode().partition("theorem forward")
    src = prefix + (Path(__file__).with_name("domain37") / "SignedTransfers.lean").read_text(encoding="utf8")
    if not sep or _digest(src) != _SIGNED_DIGEST:
        raise ValueError("Changed continuation proof")
    return src


def check_ready(pid, work, compiler, interface):
    """Try full equivalence first for submissions that allow signed totals."""
    if (pid != "P0009" or interface[0] != "WholeReference"
            or interface[-1] != {"fixed": "WholeReference.model p"} or proof_limits.expired()):
        return None
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(180):
            proof_limits.mark_phase("signed-continuation")
            src = signed_source()
            if not isinstance(compiler, basis.rows.LeanWithImports):
                compiler = basis.with_mathlib(compiler)
            log = basis.rows.run_lean(compiler, work, ["--stdin"], src)
            names = ["Rescue.forward", "Rescue.reverse", "signedContinuation37"]
            basis.rows.audit(log, names)
            if proof_limits.expired() or "sorryAx" in log or "declaration uses 'sorry'" in log:
                return None
            proof = dict(status="equivalent", criterion="PlanGraph.Equivalent", theorems=names,
                         scope="reference-only", route="signed-continuation", source_sha256=_digest(src),
                         log_sha256=_digest(log),
                         compiled_submission_sha256=sha256((work / "Submission.lean").read_bytes()).hexdigest(),
                         reference_sha256=sha256((work / "WholeReference.lean").read_bytes()).hexdigest())
            return dict(problem=pid, stage="lean", whole="equivalent", proof_route=proof["route"],
                        business_status="equivalent", effective_check={"fixed": proof},
                        certificate="universal-whole-equivalence")
    except (OSError, RuntimeError, ValueError, KeyError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)
