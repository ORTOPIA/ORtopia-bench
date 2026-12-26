"""Current R20 model scopes. No example hash or old score can certify a submission."""

import json
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

import proof_limits
from whole import basis
from . import late_adapter as late, library


_PREFIX = """import CheckSubmission
import InterfaceTest
import PlanGraph
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open WholeReference
noncomputable section
namespace Revised32
theorem direction (p : Parameter) :
    (WholeReference.model p).sense = (_root_.submitted p).sense := by rfl
"""

_TRAFFIC = """
theorem involution (p : Parameter) (d : Input p) :
    Traffic.sides (Traffic.sides d) = d :=
  (R15.result p).2 d

theorem coherentGraph (p : Parameter) :
    PlanGraph.Equivalent (Traffic.problem p) (Traffic.corrected p) :=
  Traffic.fullClaim p

theorem preparedGraph (p : Parameter) :
    PlanGraph.Equivalent (R15.baseline p) (R15.entry p) :=
  (R15.result p).1

-- Explicitly check every component of the live model on the encoded input.
theorem preparedRows (p : Parameter) (d : Input p) (x : (submitted p).Raw d) :
    ((R15.entry p).feasible d x ↔
      (submitted p).feasible (Traffic.sides (R15.prepare d)) x) ∧
    (R15.entry p).observe d x = (submitted p).observe (Traffic.sides (R15.prepare d)) x ∧
    (R15.entry p).value d x = (submitted p).value (Traffic.sides (R15.prepare d)) x :=
  ⟨Iff.rfl,rfl,rfl⟩
"""

_CARE = """
open Care
theorem twoModes (p : Parameter) (live : Bool) :
    PlanGraph.Equivalent (CareModes.reference p live) (CareModes.candidate p live) :=
  (CareModes.result p live).1

theorem liveRows (p : Parameter) (d : Input p) (x : Data p) :
    (CareModes.candidate p true).feasible d x ↔
    (submitted p).feasible d x ∧ wellFormed d x :=
  (CareModes.result p true).2 d x

-- Operational equivalence requires the weight support and summability laws
-- for all admissible submitted solutions. These are explicit hypotheses.
theorem operation (p : Parameter)
    (support : ∀ d, (WholeReference.model p).accepts d →
      ∀ x : Data p, (submitted p).feasible d x → wellFormed d x) :
    PlanGraph.Equivalent (CareModes.reference p true) (submitted p) := by
  have eq := twoModes p true
  refine ⟨direction p,?_⟩
  intro d hd b r
  rw [eq.2 d hd b r]
  constructor
  · rintro ⟨x,hx,hb,hr⟩
    exact ⟨x,((liveRows p d x).mp hx).1,hb,hr⟩
  · rintro ⟨x,hx,hb,hr⟩
    exact ⟨x,(liveRows p d x).mpr ⟨hx,support d hd x hx⟩,hb,hr⟩

-- Calibration drops the closure requirement. It compares an adapted model.
theorem calibration (p : Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (CareModes.candidate p false) := by
  have eq := twoModes p false
  refine ⟨direction p,?_⟩
  intro d hd b r
  rw [← eq.2 d hd b r]
  constructor
  · rintro ⟨x,hx,hb,hr⟩
    exact ⟨x,⟨hx,fun contra => by contradiction⟩,hb,hr⟩
  · rintro ⟨x,hx,hb,hr⟩
    exact ⟨x,hx.1,hb,hr⟩
"""

_EPIGRAPH = """
variable {p : Parameter}
theorem earned (d : Input p) (x : Plan p) (r : ℝ)
    (h : (submitted p).feasible d (x,r)) (c : p.Curve) :
    revenue d x c ≤ d.benchmark c ∧ 0 ≤ r ∧ r ≤ 1 ∧
    1 - revenue d x c / d.benchmark c ≤ r := by
  have u := h.2.2.2.2 c
  refine ⟨?_,u.2.1.1,u.2.1.2,?_⟩
  · simpa only [revenue, ne_eq, ite_not] using u.1.2
  · simpa only [revenue, ne_eq, ite_not] using u.2.2

theorem tighten (d : Input p) (x : Plan p) (r t : ℝ)
    (h : (submitted p).feasible d (x,r)) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hu : upper d x t) : (submitted p).feasible d (x,t) := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro c
  refine ⟨(h.2.2.2.2 c).1,⟨h0,h1⟩,?_⟩
  simpa only [revenue, ne_eq, ite_not] using hu c

theorem minimum (d : Input p) (x : Plan p) (hC : Nonempty p.Curve)
    (h : ∃ r, (submitted p).feasible d (x,r)) :
    IsLeast {r | (submitted p).feasible d (x,r)} ((directModel p).value d x) := by
  obtain ⟨r,hr⟩ := h
  have ub : upper d x r := fun c => (earned d x r hr c).2.2.2
  have low := leastIsOriginal d x hC ⟨r,ub⟩
  obtain ⟨c⟩ := hC
  have pos : 0 < d.benchmark c := hr.2.2.2.1 c
  have e := earned d x r hr c
  have lo : 0 ≤ (directModel p).value d x :=
    (sub_nonneg.mpr ((div_le_one pos).mpr e.1)).trans (low.1 c)
  refine ⟨tighten d x r _ hr lo ((low.2 ub).trans e.2.2.1) low.1,?_⟩
  exact fun s hs => low.2 (show upper d x s from fun j => (earned d x s hs j).2.2.2)

-- Compare attainable upper thresholds, not the sets of redundant bounds.
-- The exact residual obligation is equality of feasible pricing policies.
theorem thresholds (d : Input p) (x : Plan p) (hC : Nonempty p.Curve) :
    (∀ t : ℝ, (∃ r, (model p).feasible d (x,r) ∧ r ≤ t) ↔
              (∃ r, (submitted p).feasible d (x,r) ∧ r ≤ t)) ↔
    ((∃ r, (model p).feasible d (x,r)) ↔ (∃ r, (submitted p).feasible d (x,r))) := by
  constructor
  · intro e
    constructor
    · rintro ⟨r,h⟩
      obtain ⟨s,hs,_⟩ := (e r).mp ⟨r,h,le_rfl⟩
      exact ⟨s,hs⟩
    · rintro ⟨s,h⟩
      obtain ⟨r,hr,_⟩ := (e s).mpr ⟨s,h,le_rfl⟩
      exact ⟨r,hr⟩
  · intro e t
    constructor
    · rintro ⟨r,h,ht⟩
      have m := minimum d x hC (e.mp ⟨r,h⟩)
      have l := leastIsOriginal d x hC ⟨r,h.2⟩
      exact ⟨_,m.1,(l.2 h.2).trans ht⟩
    · rintro ⟨s,h,ht⟩
      obtain ⟨r,hr⟩ := e.mpr ⟨s,h⟩
      have m := minimum d x hC ⟨s,h⟩
      have l := leastIsOriginal d x hC ⟨r,hr.2⟩
      exact ⟨(directModel p).value d x,⟨hr.1,l.1⟩,(m.2 h).trans ht⟩

theorem reporting (d : Input p) (x : Plan p) (r : ℝ) :
    (submitted p).value d (x,r) = r ∧ (submitted p).observe d (x,r) = x := ⟨rfl,rfl⟩
"""

_GATES = {
    "P0190": (_TRAFFIC, ("involution", "coherentGraph", "preparedGraph", "preparedRows")),
    "P0452": (_CARE, ("twoModes", "liveRows", "operation", "calibration")),
    "P0522": (_EPIGRAPH, ("earned", "tighten", "minimum", "thresholds", "reporting")),
}


def supported():
    return frozenset(_GATES)


def _gate(pid):
    body, names = _GATES[pid]
    names = ["Revised32." + n for n in ("direction", *names)]
    code = _PREFIX + body + "\nend Revised32\nend\n"
    return code + "".join(f"#print axioms {n}\n" for n in names), names


_CLAIM = {
    "P0190": (
        "domain-restricted", "PlanGraph.Equivalent (R15.baseline p) (R15.entry p)",
        "Prepare safety and speed flags from traffic data, validate road/lane incidence and "
        "green intervals, then swap left/right neighbor columns by an involution.",
        "The graph theorem uses R15.valid inputs. It does not assert equivalence for arbitrary flags.",
    ),
    "P0452": (
        "two-modes", "CareModes.reference and CareModes.candidate in each mode",
        "Full452.whole proves both modes after dropping unused weights outside the support. "
        "Full452.liveActual derives summability and checks the current model in live operation.",
        "The submitted rows require closure. The calibration comparison uses the explicit "
        "two-mode interpretation and cannot remove closure from a new submission.",
    ),
    "P0522": (
        "epigraph-projection", "Equal attainable regret thresholds iff feasible policy projections agree",
        "For a nonempty curve class, every feasible submitted policy attains exactly the "
        "reference direct regret as its least upper bound variable.",
        "The threshold theorem requires equality of the sets of feasible policies. "
        "Full522.actual proves equality of all lower bounds and optimal decisions on the common "
        "measurable price and demand history under faithfulOps and paperBounds. It does not "
        "deduce those laws from an unconstrained expectation operator.",
    ),
}


_SUPPLEMENTS = {
    "P0452": {
        "Bound.lean": "278a8cfa3bdc97b1845e12aef57f1270a2d32bc009d83bf192edda39609807c1",
        "Full.lean": "8f5800c735219aea82b4511a245f12aeff5724c7be04ede076a7ea9a48d63048"
    },
    "P0522": {
        "Full.lean": "04e49419aaafa45c7ac71c43184600860af68f6da6edf3e03a0967ac0e1782df",
        "Actual.lean": "1434590fea86d145ecd762615cd05086b358e316318fbcbb676401f3cc1eaa4e"
    }
}


def _sources(pid):
    key = f"late/r20/{pid}/plan.json"
    folder = (library.ROOT / key).parent
    plan = json.loads(late._read(folder / "plan.json", library._index()[key]))
    if (plan["problem"], plan["round"], plan["inputs"]) != (pid, "r20", ["Submission.lean"]):
        raise ValueError("Unexpected revision proof plan")
    for name in ("InterfaceTest.lean", "CheckSubmission.lean"):
        yield name, late._read(folder / name, plan["hashes"][name]), plan["targets"].get(name, [])
    src, names = _gate(pid)
    yield "Revised32.lean", src.encode(), names
    if pid == "P0522":
        # The minimax lemmas contain no active policy. Actual.lean connects
        # them to this submission under the explicit common law and history.
        path = "late/r26/P0522/plan.json"
        other = json.loads(late._read(library.ROOT / path, library._index()[path]))
        for k in ("WholeReference.lean", "InterfaceTest.lean"):
            if other["hashes"][k] != plan["hashes"][k]:
                raise ValueError("Incompatible policy interface")
        raw = late._read((library.ROOT / path).with_name("Search.lean"), other["hashes"]["Search.lean"])
        yield "Search.lean", raw, other["targets"]["Search.lean"]
    for name, digest in _SUPPLEMENTS.get(pid, {}).items():
        raw = late._read(library.ROOT / "scope32" / pid / name, digest)
        names = re.findall(r"(?m)^#print axioms (\S+)", raw.decode("utf8"))
        if not names:
            raise ValueError("Missing proof obligations")
        yield name, raw, names


def _check(pid, work, compiler, out):
    from . import r20

    for name, raw in r20._reference(pid).items():
        if (work / name).read_bytes() != raw:
            raise ValueError("R20 reference differs")
    if not (work / "Submission.olean").is_file() or not (work / "Submission.lean").is_file():
        raise ValueError("Missing active submission")
    for module in work.glob("*.olean"):
        if module.stem not in ("InterfaceTest", "CheckSubmission", "Revised32"):
            shutil.copyfile(module, out / module.name)
    sources, logs, proofs = {}, {}, []
    for name, source, targets in _sources(pid):
        proof_limits.mark_phase("revised-interpretation-" + name[:-5])
        (out / name).write_bytes(source)
        log = basis.rows.run_lean(
            compiler, out, ["-Dlinter.unusedVariables=false", "-o", name[:-5] + ".olean", name]
        )
        library.audit(log, targets)
        basis.rows.audit(log, targets)
        sources[name] = late._hash(source)
        logs[name] = late._hash(log.encode())
        proofs.extend(targets)
    if proof_limits.expired():
        return None
    scope, claim, interpretation, limitation = _CLAIM[pid]
    applied = pid == "P0190"
    return dict(
        status="equivalent" if applied else "local-lemma",
        scope=scope, applies_to_submission=applied, certifies_manuscript=False,
        criterion="PlanGraph.Equivalent" if applied else "local",
        claim=claim, limitation=limitation, interpretation=interpretation,
        theorems=proofs, route="interpreted-graph", audited=True,
        compiled_submission_sha256=late._hash((work / "Submission.lean").read_bytes()),
        reference_sha256=late._hash((work / "WholeReference.lean").read_bytes()),
        module_sha256=sources, log_sha256=logs,
    )


def check_ready(pid, work, compiler):
    """Add a scoped certificate to the current R20 receipt, preserving the raw search."""
    if pid not in _GATES or proof_limits.expired():
        return None
    phase = proof_limits.current_phase()
    try:
        with proof_limits.attempt_window(420), tempfile.TemporaryDirectory(prefix="r20-scopes-") as tmp:
            return _check(pid, Path(work), compiler, Path(tmp))
    except (ValueError, OSError, RuntimeError, KeyError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)

