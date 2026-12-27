"""Typed business goals for re-elaborated proof modules.

The exported names only select tactics. Conclusions always mention the actual
Submission and the unchanged reference, including reference input admission.
In particular, never promote a negated PlanGraph.Equivalent by itself.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

import proof_limits

from whole import basis

FEAS = """∃ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d ∧
    (((∃ x, (WholeReference.model p).feasible d x) ∧ ¬∃ y, (submitted p).feasible d y) ∨
     ((∃ x, (submitted p).feasible d x) ∧ ¬∃ y, (WholeReference.model p).feasible d y))"""

DECODE = """∀ p : GParam, ∃ out : (d : GInput p) → (submitted p).Raw d → GPlan p,
    PlanGraph.Equivalent (WholeReference.model p) {submitted p with observe := out}"""

INDEX = """∀ p : GParam, (∀ d : GInput p, back (Ports.oneBased d) = d) ∧
    ((WholeReference.model p).sense = (submitted p).sense ∧ ∀ d : GInput p,
      (WholeReference.model p).accepts d → ∀ plan v,
      PlanGraph.Reachable (WholeReference.model p) d plan v ↔
      PlanGraph.Reachable (submitted p) (Ports.oneBased d) plan v)"""

THRESHOLD = """∀ p : GParam, (WholeReference.model p).sense = .min ∧ (submitted p).sense = .min ∧
    ∀ d, (WholeReference.model p).accepts d → ∀ z : ℝ,
    ((∃ x, (WholeReference.model p).feasible d x ∧ (WholeReference.model p).value d x ≤ z) ↔
     ∃ y, (submitted p).feasible d y ∧ (submitted p).value d y ≤ z)"""

# Each pair is a search hint for a candidate threshold. Lean must prove
# strict improvement, a feasible witness, and a bound for *every* opponent.
COST_HINTS = {
    "P0502": ("BusLoad.optima", False, "4", "6",
              "⟨BusLoad.replace, h.2.2.1, h.2.2.2.1⟩", "h.2.1.2.2"),
    "P0114": ("R14separation", True, "-1", "0", "⟨Small.x,h.2.1⟩", "h.2.2"),
    "P0439": ("R14separation", False, "0", "250", "h.2.1", "h.2.2"),
    "P0483": ("R14.separation", False, "23/4", "27/4", "h.2.1", "h.2.2.2"),
    "P0484": ("R14.separation", False, "0", "1", "h.2.1",
              "fun y hy => le_of_eq (h.2.2 y hy).symm"),
}


def cost(hint):
    name, ref, low, high, attains, bound = hint
    a, b = "WholeReference.model p", "submitted p"
    if not ref:
        a, b = b, a
    goal = f"""∃ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d ∧
    ({a}).sense = .min ∧ ({b}).sense = .min ∧ ∃ lo hi : ℝ, lo < hi ∧
    (∃ x, ({a}).feasible d x ∧ ({a}).value d x = lo) ∧
    (∀ y, ({b}).feasible d y → hi ≤ ({b}).value d y)"""
    proof = f"""have h := {name}
  exact ⟨_, _, h.1, rfl, rfl, {low}, {high}, by norm_num, {attains}, {bound}⟩"""
    return "separated-cost", "strict-attainable-bound", goal, proof


def goal_for(pid, exports):
    from . import pointwise31
    if pid == "P0449" and "R14.different" in exports:
        return "separated-feasibility", "tie-outside-demand-support", FEAS, """let u : GInput p := .inr d
  let c : (faithful p).Raw u := (Sum.inr f,w)
  have ok : (gold p).accepts u := legal
  have cf : (faithful p).feasible u c := ⟨f,rfl,run⟩
  obtain ⟨x,hx,_,_⟩ := ((effective p).2 u ok _ _).mpr ⟨c,cf,rfl,rfl⟩
  refine ⟨p,u,ok,.inl ⟨⟨x,hx⟩,?_⟩⟩
  rintro ⟨y,hy⟩
  obtain ⟨g,_,all⟩ := hy.2.1 d rfl
  let v : Demand p := fun _ _ _ => 1
  obtain ⟨b,_,unique⟩ := (all 0 d.initial v ⟨legal.1.2.2.1, by decide⟩).2.1
  let empty : Send p := fun _ _ o => if o = none then 1 else 0
  let loaded : Send p := fun _ _ o => if o = none then 0 else 1
  have l := unique empty
  have r := unique loaded
  simp [empty,loaded,d,v,p,I,Mode,L,Fintype.sum_option] at l r
  have ne := congrFun (congrFun (congrFun (l.trans r.symm) 0) 0) none
  exact Nat.one_ne_zero ne"""
    if pid == "P0415" and "R14" in exports:
        return "vehicle"
    if pid == "P0445" and "R14" in exports:
        return "first-sale"
    if pid in pointwise31.SPECS:
        name, scope, _, goal, proof = pointwise31.SPECS[pid]
        if name in exports:
            return "counterexample-needs-review", scope, goal, proof
    if pid == "P0463" and "Dispatch.law" in exports:
        return "tours"
    if pid == "P0462" and "R13exact" in exports:
        return "variants"
    if pid in COST_HINTS and COST_HINTS[pid][0] in exports:
        return cost(COST_HINTS[pid])
    if "StrictCheck.Decoded" in exports:
        return "equivalent", "plan-decoder", DECODE, "exact StrictCheck.Decoded"
    if "StrictCheck.Values" in exports and pid in ("P0199", "P0204"):
        canonical = {"P0199": "Intermodal.pad", "P0204": "Dock.plan"}[pid]
        return "equivalent", "canonical-inactive-coordinates", f"""∀ p : GParam,
    PlanGraph.Equivalent {{WholeReference.model p with observe := fun d x => {canonical} d x}}
      (submitted p)""", "exact fullClaim"
    if "R14" in exports and pid == "P0202":
        return "equivalent", "invertible-index-shift", INDEX, "exact R14"
    if "R14.threshold" in exports:
        return "equivalent", "schedule-projection-and-extension", f"""({THRESHOLD}) ∧
    (∀ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d →
      (∀ x, (submitted p).feasible d x →
        (WholeReference.model p).feasible d (Kitchen.project d x) ∧
        (submitted p).value d x = (WholeReference.model p).value d (Kitchen.project d x) ∧
        (submitted p).observe d x = (WholeReference.model p).observe d (Kitchen.project d x)) ∧
      (∀ y, (WholeReference.model p).feasible d y →
        (submitted p).feasible d (Kitchen.extend d y) ∧
        (submitted p).value d (Kitchen.extend d y) ≤ (WholeReference.model p).value d y))""", """refine ⟨R14.threshold, ?_⟩
  intro p d h
  constructor
  · intro x hx
    have a := (Kitchen.verbatim d x).mp hx
    exact ⟨Kitchen.projectValid h a, Kitchen.projectCost d x, Kitchen.projectPlan a⟩
  · intro y hy
    exact ⟨(Kitchen.verbatim _ _).mpr (Kitchen.extendOK h hy), Kitchen.extendCost h y⟩"""
    if "R14.sameValues" in exports and pid == "P0446":
        return "equivalent", "policy-on-observed-histories", """∀ p : GParam, PlanGraph.Equivalent
      (Booking.onPaths p (WholeReference.model p)) (Booking.onPaths p (submitted p))""", """intro p
  exact ⟨rfl, fun d h => (effective p).2 d (previous p d h)⟩"""
    if "R14" in exports and pid == "P0460":
        return "equivalent", "catalog-preserving-all-actions", """∀ p : GParam,
    (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d →
      (∀ s a, PhysicalFreight.actionOK (encoded d) s a ↔ PhysicalFreight.actionOK d s a) ∧
      (∀ y, (submitted p).feasible (encoded d) y →
        ∃ x, (WholeReference.model p).feasible d x ∧
          (WholeReference.model p).value d x = (submitted p).value (encoded d) y ∧
          x.choose = y.1) ∧
      (∀ v : ℝ, (∃ x, (WholeReference.model p).feasible d x ∧ v ≤ (WholeReference.model p).value d x) ↔
          (∃ y, (submitted p).feasible (encoded d) y ∧ v ≤ (submitted p).value (encoded d) y))""", """intro p
  refine ⟨rfl, ?_⟩
  intro d h
  refine ⟨sameActions d, ?_, (R14 p).2 d h⟩
  rintro ⟨x,u⟩ hx
  exact ⟨⟨x,u⟩, ((matchRows d ⟨x,u⟩).mp hx).1, rfl, rfl⟩"""
    if "R14" in exports and pid == "P0458":
        return "equivalent", "joint-volume-and-cost", """∀ p : GParam,
    (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d → ∀ m v,
    (∃ x, (WholeReference.model p).feasible d x ∧ x.volume = m ∧ (WholeReference.model p).value d x = v) ↔
    (∃ y, (submitted p).feasible d y ∧ y.1.volume = m ∧ (submitted p).value d y = v)""", "exact R14"
    if "target19" in exports:
        return "separated-observable", "unattainable-pathwise-reward", """∃ (p : GParam) (d : GInput p),
    (WholeReference.model p).accepts d ∧ ∃ v : GValue p,
    (∃ x, (WholeReference.model p).feasible d x ∧ ∀ o, v o ≤ (WholeReference.model p).value d x o) ∧
    ¬ ∃ y, (submitted p).feasible d y ∧ ∀ o, v o ≤ (submitted p).value d y o""", "exact target19"
    if "R14result" in exports and pid == "P0467":
        return "separated-observable", "nonmeasurable-public-control", """∃ (p : GParam) (d : GInput p),
    (WholeReference.model p).accepts d ∧
    (∃ x, (submitted p).feasible d x ∧ ¬ Measurable (Function.uncurry ((submitted p).observe d x))) ∧
    (∀ y, (WholeReference.model p).feasible d y →
      Measurable (Function.uncurry ((WholeReference.model p).observe d y)))""", """obtain ⟨s,hs⟩ := NonJoint.notBorel
  exact ⟨_, _, NonJoint.ok, ⟨_, NonJoint.feasible s, NonJoint.notJoint s hs⟩,
    fun _ h => h.2.1⟩"""
    if pid == "P0492" and "R14.separation" in exports:
        return "separated-observable", "initial-value", """∃ (p : GParam) (d : GInput p) (u : WholeReference.U p),
    u.val = 0 ∧ (WholeReference.model p).accepts d ∧
    (∃ x, (WholeReference.model p).feasible d x ∧ (WholeReference.model p).value d x u d.initial = 1) ∧
    (∀ y, (submitted p).value d y u d.initial = 0)""", "exact ⟨R14.p, R14.d, 0, rfl, R14.separation⟩"
    if "R14attainable" in exports:
        return "separated-observable", "attainable-reward", """∃ (p : GParam) (d : GInput p),
    (WholeReference.model p).accepts d ∧ (submitted p).accepts d ∧
    (∃ y, (submitted p).feasible d y ∧ (submitted p).value d y = 0) ∧
    ¬ (∃ x, (WholeReference.model p).feasible d x ∧ (WholeReference.model p).value d x = 0)""", "exact R14attainable"
    if "noSubmission" in exports and pid == "P0159":
        proof = """refine ⟨P, dat (1/2), valid _, .inl ⟨⟨plan, serves _⟩, ?_⟩⟩
  exact fun ⟨x,h⟩ => noSubmission x h"""
    elif pid == "P0072" and "MissingRoad.discrepancy" in exports:
        proof = """refine ⟨_, _, MissingRoad.valid 4, .inr ⟨⟨_, MissingRoad.schedule 4⟩, ?_⟩⟩
  exact fun ⟨x,h⟩ => MissingRoad.noGold x h"""
    elif "Baseline.separation" in exports:
        proof = """obtain ⟨a, ⟨x, hx, _⟩, b⟩ := Baseline.separation
  exact ⟨_, _, a, .inl ⟨⟨x, hx⟩, b⟩⟩"""
    elif "R14separation" in exports and pid in ("P0464", "P0501"):
        proof = """obtain ⟨p,d,h,_,a,b⟩ := R14separation
  first | exact ⟨p,d,h,.inl ⟨a,b⟩⟩ | exact ⟨p,d,h,.inr ⟨a,b⟩⟩"""
    else:
        choices = [name for name in ("R14physical", "R14separation", "R14.separation")
                   if name in exports]
        if not choices or pid == "P0019":
            return None
        proof = "first" + "".join(
            f"\n  | exact ⟨_, _, {n}.1, .{side} {n}.{path}⟩"
            for n in choices for path in ("2", "2.2") for side in ("inl", "inr")
        )
    return "separated-feasibility", "one-sided-existence", FEAS, proof


def gate_for(pid, modules, exports):
    spec = goal_for(pid, exports)
    if not spec:
        return
    if spec == "first-sale":
        # Upgrade imports the tactics used here. The full Mathlib.Tactic
        # umbrella is absent from minimal installations.
        code = Path(__file__).with_name("first_sale31.lean").read_text(encoding="utf-8-sig")
        return ("separated-observable", "positive-time-policy-separation",
                code.replace("import Mathlib.Tactic\n", "", 1))
    if spec == "vehicle":
        root = Path(__file__).with_name("road31")
        chunks = ["import Upgrade"]
        for module in ("Base", "Shape", "Rows", "Timing", "Exchange"):
            parts = (root / f"{module}.lean").read_text(encoding="utf-8-sig").splitlines()
            chunks.extend(line for line in parts if line not in {
                "import Base", "import Rows", "import Timing", "import Shape"})
        chunks.append("""theorem ortopiaStrict : ¬∀ p : GParam,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := R14
#print axioms ortopiaStrict
""")
        return "equivalent", "vehicle-permutation", "\n".join(chunks)
    if spec == "tours":
        return ("equivalent", "complete-route-graph",
                Path(__file__).with_name("tour31.lean").read_text(encoding="utf8"))
    if spec == "variants":
        return ("convention-dependent", "both-allocation-rules",
                Path(__file__).with_name("allocation31.lean").read_text(encoding="utf8"))
    status, scope, goal, proof = spec
    code = "".join(f"import {m}\n" for m in ["PlanGraph", "Submission", *modules])
    if scope == "tie-outside-demand-support":
        code += "open FleetContinuationScopes Dispatch R14 Classical\nopen scoped BigOperators\n"
    if status == "counterexample-needs-review":
        from . import pointwise31
        code += "open " + pointwise31.SPECS[pid][2] + "\nopen scoped BigOperators\n"
    if pid in COST_HINTS:
        code += "import Mathlib.Tactic.NormNum\n"
    code += f"""
set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
noncomputable section
theorem ortopiaTransfer : {goal} := by
  {proof}
end
#print axioms ortopiaTransfer
"""
    return status, scope, code


def check(pid, modules, exports, compiler, work, *, models=None):
    from . import recovery35, reform38, transfer39

    gate = gate_for(pid, modules, exports)
    if gate is None:
        return
    status, scope, code = gate
    proved = reform38.attempt(pid, code, ["ortopiaTransfer"], compiler, work, models=models)
    special = None if proved else transfer39.attempt(pid, scope, code, compiler, work, models=models)
    if special:
        code, log, semantic = special
        extra = {"semantic39": semantic}
    elif proved:
        code, log, reform = proved
        extra = {"reformulation_proof": reform}
    else:
        code, log, recovery = recovery35.check(pid, scope, code, compiler, work)
        extra = {"recovery_proof": recovery} if recovery else {}
    if scope == "positive-time-policy-separation":
        names = ["FirstSale31.checked", "FirstSale31.revenue", "FirstSale31.mismatch"]
        basis.rows.audit(log, names)
        return dict(status="different", business_status=status, scope=scope, theorems=names,
                    observable="intensity before first sale on (0, 1] under uniform private seeds",
                    attainable_by="reference", limitation="No difference in optimal revenues is asserted.",
                    gate_sha256=sha256(code.encode()).hexdigest(),
                    audit_sha256=sha256(log.encode()).hexdigest(), **extra)
    if scope == "vehicle-permutation":
        names = ["Road31.exchange", "ortopiaStrict"]
        basis.rows.audit(log, names)
        return dict(status="different", business_status=status, scope=scope, theorems=names,
                    gate_sha256=sha256(code.encode()).hexdigest(),
                    audit_sha256=sha256(log.encode()).hexdigest(), **extra)
    if scope == "complete-route-graph":
        names = ["Tour31.verified"]
        basis.rows.audit(log, names)
        return dict(status="equivalent", business_status=status, scope=scope, theorems=names,
                    gate_sha256=sha256(code.encode()).hexdigest(),
                    audit_sha256=sha256(log.encode()).hexdigest())
    if status == "convention-dependent":
        names = ["IntegralAllocation.underBoth"]
        basis.rows.audit(log, names)
        return dict(status=status, business_status=status, scope=scope, theorems=names,
                    reference="AllocationVariants.lean",
                    gate_sha256=sha256(code.encode()).hexdigest(),
                    audit_sha256=sha256(log.encode()).hexdigest())
    basis.rows.audit(log, ["ortopiaTransfer"])
    return dict(business_status=status, scope=scope, theorems=["ortopiaTransfer"],
                gate_sha256=sha256(code.encode()).hexdigest(),
                audit_sha256=sha256(log.encode()).hexdigest(), **extra)

def candidate_scopes(pid, routes):
    """Show potential proof attempts without calling Lean or assigning results."""
    scopes = set()
    for route in routes:
        if route["source"] != "Submission":
            continue
        for oid in route["modules"].values():
            goal = goal_for(pid, _printed_symbols(oid))
            if goal:
                scopes.add(goal if isinstance(goal, str) else goal[1])
    return sorted(scopes)


def _printed_symbols(oid):
    from . import templates
    return set(re.findall(r"(?m)^#print axioms ([a-zA-Z0-9_'.]+)", templates.source(oid).decode("utf8")))


def check_ready(pid, work, compiler, interface):
    """Try only library prefixes that advertise a stronger, typed goal."""
    from . import templates

    if pid == "P0462":
        if interface[0] != "AllocationVariants" or set(interface[-1]) != {"divisible", "wholeUnits"}:
            return None
    elif interface[0] != "WholeReference" or list(interface[-1]) != ["fixed"]:
        return None
    seen = set()
    for route in templates.index().get(pid, ()):
        if route["source"] != "Submission" or proof_limits.expired():
            continue
        prefix = {}
        for name, oid in route["modules"].items():
            prefix[name] = oid
            if tuple(prefix.values()) in seen:
                continue
            seen.add(tuple(prefix.values()))
            if not goal_for(pid, _printed_symbols(oid)):
                continue
            try:
                proof_limits.mark_phase("decision-transfer")
                with proof_limits.attempt_window(300):
                    evidence = templates._try(
                        dict(route, modules=prefix), work, compiler, set(), transfer=pid
                    )
                if not evidence or proof_limits.expired():
                    continue
                result = evidence["business_status"]
                if result == "convention-dependent":
                    return dict(problem=pid, stage="lean", whole=result,
                                proof_route="decision-transfer", business_status=result,
                                scope=evidence["scope"], strict_check=evidence,
                                variants={"divisible": "equivalent", "wholeUnits": "different"},
                                certificate="conditional-variant-proofs")
                if evidence["status"] == "equivalent":
                    certificate = "universal-whole-equivalence"
                elif evidence["status"] == "different":
                    certificate = "refutation-of-whole-equivalence"
                else:
                    certificate = "current-reformulation"
                receipt = dict(problem=pid, stage="lean", whole=evidence["status"],
                               proof_route="decision-transfer", business_status=result,
                               scope=evidence["scope"], effective_check={"fixed": evidence},
                               certificate=certificate)
                recovery = evidence.pop("recovery_proof", None)
                if recovery and result == "equivalent":
                    receipt["recovery_proof"] = dict(
                        recovery, compiled_submission_sha256=evidence["compiled_submission_sha256"],
                        reference_sha256=evidence["reference_sha256"],
                    )
                return receipt
            except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired):
                continue
    return None
