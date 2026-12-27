"""Recheck the strength of an R20 separation against the two live models.

The probes are conjectures. Lean has to prove an existence discrepancy on
one accepted input, or a reachable cost and a *uniformly* separated lower
bound on every solution of the other minimization problem. An individual
pair with different costs would not suffice.
"""

import subprocess

import proof_limits
from whole import basis
from . import late_adapter as late, library


# Each entry names the input already constructed in the underlying proof.
# In the fourth column, True means the submitted side is the feasible one.
_EXISTENCE = {
    "P0452": ("CareSeparation", "par", "dX", False,
              "The calibrated mean is feasible but the submitted support closure is impossible."),
    "P0478": ("FullRail39", "p", "d", True,
              "The submitted plan serves a full day by truncating a two-cluster cover to one. The reference has no feasible schedule."),
    "P0480": ("R20Probe", "p", "d", True,
              "The submitted projection is feasible but no reference envelope satisfies the bound."),
    "P0494": ("Search494", "p", "d", False,
              "The reference can serve all tasks and no submitted route is feasible."),
}

_COST = {
    "P0462": ("AllocationWitness", "2", False, """  obtain ⟨h,hr,hs,h1,h2,hgap⟩ := R20Probe.checked
  exact ⟨h,hr,hs,1,2,h1.1,hgap,fun y hy => h2.2 ⟨y,hy,rfl⟩⟩""",
              "The least attainable costs on the divisible input are 1 and 2."),
    "P0483": ("Search483", "p", False, """  obtain ⟨h,hr,hs,hx,hb,hgap⟩ := R20Probe.checked
  exact ⟨h,hr,hs,6,9,hx,hgap,hb⟩""",
              "The reference attains 6 and every submitted cost is at least 9."),
    "P0493": ("RingExample", "p", True, """  obtain ⟨h,hr,hs,_,hx,_⟩ := R20Probe.checked
  let v := (submitted p).value d (offer 1)
  exact ⟨h,hr,hs,v,v+1,⟨offer 1,hx,rfl⟩,lt_add_one v,
    RingExample.counterexample.2.2.2.2⟩""",
              "One submitted offer costs at least one unit less than every reference offer."),
}

# A corrected physical interface is justified only for this version of the
# source mathematical definition. A different source requires a new review.
_MANUSCRIPTS = {
    "P0516": "44e029ed37bf13de1a8c1a4aff5d3c0ceaface6498717a55dd8bd37752034507",
    "P0522": "c2919f90d499a43c429a38325aa192ccabbcb825c39bcec02d295cd0c1cb5f68",
}


def _manuscript(pid):
    path = basis.rows.problem_dirs()[pid] / "mathematical_model.tex"
    digest = late._hash(path.read_text(encoding="utf-8").encode())
    if digest != _MANUSCRIPTS[pid]:
        raise ValueError("Reference mathematical definition changed")
    return digest


_PHYSICAL = {
    "P0516": (
        "recovery", "recovery516.lean",
        "913fd20e19b37b4a5c5a5c62987cfddd17506a465de36582aae30f36d3308a93",
        ["Stock39.dynamics", "Stock39.along", "Stock39.recover", "Stock39.physical"],
        "For every accepted primitive input, build the history from past quotations, "
        "order levels and observed sales, and compute stock by the period recursion. "
        "Feasible policies transfer both ways at identical value, including on laws "
        "with null paths. This does not equate arbitrary caller-supplied stock traces.",
    ),
    "P0522": (
        "recovery", "recovery522.lean",
        "45f4e7f4db8ab0fc1804e7aa10495d1f5c2739e5e0499ec2b64f0391bd5ab9d9",
        ["Regret39.measurable", "Regret39.rows", "Regret39.necessaryAndSufficient",
         "Regret39.recover", "Pricing40.durations", "Pricing40.twoPrices",
         "Pricing40.supporting", "Pricing40.bounds", "Pricing40.regret",
         "Pricing40.recover", "Pricing40.thresholds"],
        "Under the controlled demand intensity semantics on both sides, the expected "
        "sales and revenue use the compensator of the posted price. Two-price schedules "
        "give a supporting bound. The almost-sure stock constraint then implies the "
        "revenue and regret bounds. All policy thresholds agree. This uses the intensity "
        "definition and does not derive a time-change theorem from independent increments.",
    ),
}

_OBSERVATIONS = {
    "P0516": "An arbitrary off-support inventory trace need not follow the physical dynamics.",
    "P0522": "An abstract two-jump count does not establish a discrepancy for a unit-rate Poisson law.",
}


def _gate(pid):
    if pid in _OBSERVATIONS:
        return "observable", "", _OBSERVATIONS[pid]
    if pid in _EXISTENCE:
        namespace, p, d, reverse, detail = _EXISTENCE[pid]
        kind = "feasibility"
    elif pid in _COST:
        namespace, p, reverse, body, detail = _COST[pid]
        d = "d"
        kind = "strict-bound"
    else:
        return None
    ref = f"(WholeReference.model {p})"
    sub = f"(submitted {p})"
    left, right = (sub, ref) if reverse else (ref, sub)
    source = f"""
namespace R20Semantic39
open {namespace}
theorem separation :
    {ref}.accepts {d} ∧
"""
    if kind == "feasibility":
        term = ("⟨R20Probe.checked.1,R20Probe.checked.2.2⟩" if namespace == "R20Probe" else "R20Probe.checked")
        source += f"""    (∃ x, {left}.feasible {d} x) ∧
    ¬ (∃ y, {right}.feasible {d} y) :=
  {term}
"""
    else:
        source += f"""    {ref}.sense = .min ∧ {sub}.sense = .min ∧
    ∃ a b : ℝ, (∃ x, {left}.feasible {d} x ∧ {left}.value {d} x = a) ∧
      a < b ∧ (∀ y, {right}.feasible {d} y → b ≤ {right}.value {d} y) := by
{body}
"""
    return kind, source + "end R20Semantic39\n#print axioms R20Semantic39.separation\n", detail


def extend(pid, source, names):
    gate = _gate(pid)
    if not gate or not gate[1]:
        return source, names
    if pid == "P0478":
        names = [*names, "FullRail39.excess", "FullRail39.live", "FullRail39.separation"]
    return source + gate[1].encode(), [*names, "R20Semantic39.separation"]


def _physical(pid, compiler, out, fixed):
    """Try recovery independently. Failure must not erase the original diagnostic."""
    from . import semantic39
    kind, name, digest, names, detail = _PHYSICAL[pid]
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(120):
            proof_limits.mark_phase("r20-physical-recovery")
            mathematical_model = _manuscript(pid)
            src = late._read(late._BASE / "r20_probes" / name, digest)
            log = basis.rows.run_lean(compiler, out, ["--stdin"], src.decode())
            library.audit(log, names)
            basis.rows.audit(log, names)
            if proof_limits.expired():
                return None
            proof = semantic39.certify(pid, kind, src, log, names,
                                       binding=fixed, detail=detail, interface="r20")
            if proof:
                fixed["mathematical_model_sha256"] = mathematical_model
                fixed["module_sha256"][name] = digest
                fixed["audit_sha256"][name] = late._hash(log.encode())
                fixed["theorems"].extend(names)
                return proof
    except (OSError, RuntimeError, ValueError, KeyError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)


def attach(pid, fixed, source, log, names, compiler, out):
    if pid in _PHYSICAL:
        proof = _physical(pid, compiler, out, fixed)
        if proof:
            fixed["semantic39"] = proof
            return
    gate = _gate(pid)
    if gate:
        from . import semantic39
        proof = semantic39.certify(pid, gate[0], source, log, names,
                                   binding=fixed, detail=gate[2], interface="r20")
        if proof:
            fixed["semantic39"] = proof


def verify(pid, proof, fixed):
    """Rebuild the exact module chain, including the live witness statement."""
    from . import interface35, r20, r20_evidence as route

    gate = _gate(pid)
    if (not gate or not isinstance(proof, dict) or not isinstance(fixed, dict)
            or proof.get("problem") != pid
            or proof.get("interface") != "r20" or proof.get("audited") is not True
            or fixed.get("scope") != "r20-reference-only"
            or fixed.get("theorem") != "R20Probe.checked"):
        return False
    try:
        hashes, targets = {}, []
        for name, raw, names in route._proofs(pid, route._ROUTES[pid][0]):
            source = route._options(raw)
            if name == "Current.lean":
                source, names = extend(pid, source, names)
            hashes[name] = late._hash(source)
            targets.extend(names)
        module = "Current.lean"
        detail = gate[2]
        if pid in _PHYSICAL and "mathematical_model_sha256" in fixed:
            if fixed.get("mathematical_model_sha256") != _manuscript(pid):
                return False
            kind, module, digest, names, detail = _PHYSICAL[pid]
            if proof.get("kind") != kind:
                return False
            late._read(late._BASE / "r20_probes" / module, digest)
            hashes[module] = digest
            targets.extend(names)
        elif proof.get("kind") != gate[0]:
            return False
        logs = fixed["audit_sha256"]
        return (
            hashes == fixed["module_sha256"]
            and isinstance(logs, dict) and logs.keys() == hashes.keys()
            and all(interface35._hash(digest) for digest in logs.values())
            and fixed["reference_sha256"] == late._hash(r20._reference(pid)["WholeReference.lean"])
            and fixed["theorems"] == targets
            and proof["source_sha256"] == hashes[module]
            and proof["audit_sha256"] == fixed["audit_sha256"][module]
            and proof["theorems"] == names and proof["detail"] == detail
            and all(proof[key] == fixed[key] and interface35._hash(proof[key]) for key in
                    ("compiled_submission_sha256", "reference_sha256"))
        )
    except (KeyError, OSError, TypeError, ValueError):
        return False
