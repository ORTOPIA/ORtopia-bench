"""Separate extra feasibility requirements outside a submitted restriction.

The public two-time trajectory starts with one passenger per unit volume.
It reaches a strictly fractional expected count. The admission and evolution
proofs use only the reference interface. In particular no domain restriction,
interpretation of a time operator, or agreement of objective values is assumed.
An extra feasibility conjunct can be anywhere among the submitted rows.
"""
from whole import solver_conjunct
from whole.open_helpers import TACTIC


IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Linarith",
           "Mathlib.Algebra.BigOperators.Fin")


def _row(reference, compiled):
    if compiled.get("observe") != "x":
        return None
    if not all(name in reference for name in (
            "Time : Type", "nZone : Nat", "d.differentiable", "d.derivative",
            "d.arrivals", "d.vehicles", "d.probability", "x.interval", "x.radius",
            "x.demand", "x.supply", "d.demand0", "d.supply0", "d.volume")):
        return None
    rows = compiled.get("feasible", "")
    if not all(key in rows for key in (".volume", ".demand", ".supply")):
        return None
    return solver_conjunct.projection(rows, r"∃\s+\w+\s*:\s*\(?Nat\b")


def applicable(reference, compiled):
    return any(f(reference, compiled) is not None for f in (_row, _coverage, _load_cap))


def source(reference, compiled):
    cap = _load_cap(reference, compiled)
    if cap is not None:
        return TACTIC + _LOAD.replace("@row@", cap)
    coverage = _coverage(reference, compiled)
    if coverage is not None:
        return TACTIC + _COVER.replace("@row@", coverage)
    row = _row(reference, compiled)
    if row is None:
        raise ValueError("expected an integer count row in a public trajectory")
    return _PROOF.replace("@row@", row)


_PROOF = """
private abbrev scopeParam : GParam := ⟨Bool, 1⟩

-- Two endpoints of a horizon of length two. The common slope and the
-- trapezoidal integral agree with linear interpolation of the endpoints.
private def scopeInput : WholeReference.Input scopeParam where
  start := false
  finish := true
  horizon := 2
  volume := fun _ => 1
  demand0 := fun _ => 1
  supply0 := fun _ => 1
  arrivals := fun _ _ => 1 / 2
  vehicles := fun _ _ => 1 / 2
  derivative := fun f _ => (f true - f false) / 2
  differentiable := fun _ => True
  integrate := fun f => f false + f true
  probability := fun x _ _ _ => 1 / (2 * x)
  distance := fun _ _ _ _ => 0

private def scopePlan : WholeReference.Plan scopeParam where
  interval := fun _ => 2
  radius := fun _ _ => 1
  demand := fun t _ => if t then 3 / 2 else 1
  supply := fun t _ => if t then 3 / 2 else 1

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1000000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold scopeParam) (b := submitted scopeParam)
      scopeInput scopePlan ?_ ?_ ?_ (h scopeParam)
    · norm_num [gold, WholeReference.model, scopeInput, scopeParam]
    · dsimp only [gold, WholeReference.model]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        norm_num [scopeInput, scopePlan]
      · intro i
        exact ⟨True.intro, True.intro⟩
      · intro t i
        cases t <;> norm_num [scopeInput, scopePlan]
      · intro t i
        cases t <;> norm_num [scopeInput, scopePlan]
    · rintro ⟨y, hy, hp, _⟩
      change y = scopePlan at hp
      subst y
      dsimp only [submitted] at hy
      have counts := hy@row@ true 0
      obtain ⟨k, _, hk⟩ := counts.2.2.1
      have half : (3 : ℝ) / 2 = (k : ℝ) := by
        simpa [scopePlan, scopeInput] using hk
      have even : ((3 : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) := by
        rw [Nat.cast_add]
        norm_num
        linarith only [half]
      have bad : 3 = k + k := by exact_mod_cast even
      omega
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""


def _coverage(reference, compiled):
    if compiled.get("observe") != "x" or not all(k in reference for k in (
            "d.allRoute", "x.chosen", "d.routeLimit", "d.probability",
            "d.belongs", "d.insertable", "d.nonscheduled", "def anyUse ")):
        return None
    rows = compiled.get("feasible", "")
    if ".allRoute" in rows or ".chosen" not in rows:
        return None
    return solver_conjunct.projection(rows, r"\.belongs\b")


# The overall-route indicator can be false even with nonempty index types.
# A submission requiring coverage of the entire index type then differs on
# the zero plan. All private helper expansions are checked definitionally.
_COVER = """
private abbrev scopeParam : GParam := ⟨1, 1, 1⟩
private def scopeInput : WholeReference.Input scopeParam where
  relevant := fun _ _ => false
  belongs := fun _ _ _ => false
  insertable := fun _ _ _ => false
  nonscheduled := fun _ _ => false
  allRoute := fun _ => false
  arc := fun _ _ _ => false
  routeLimit := 1
  probability := fun _ => 1
  chooseCost := fun _ => 0
  baseCost := 0
  runCost := fun _ => 0
  adjustment := fun _ _ _ => 0
  insertCost := fun _ _ _ => 0
  linkCost := fun _ _ _ => 0

private def scopePlan : WholeReference.Plan scopeParam where
  chosen := fun _ => false
  direct := fun _ _ _ => false
  inserted := fun _ _ _ => false
  removed := fun _ _ _ => false
  linked := fun _ _ _ => false

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1300000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold scopeParam) (b := submitted scopeParam)
      scopeInput scopePlan ?_ ?_ ?_ (h scopeParam)
    · norm_num [gold, WholeReference.model, scopeInput, scopeParam, WholeReference.S,
                Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    · dsimp only [gold, WholeReference.model]
      ortopia_open h [bit, canRemove, anyUse, anyInsert, canUse, canInsert]
      norm_num [scopeInput, scopePlan, scopeParam, WholeReference.S, WholeReference.I,
                WholeReference.R, Fin.forall_fin_succ, Fin.exists_fin_succ,
                Fin.sum_univ_succ, Fin.sum_univ_zero]
      all_goals decide
    · rintro ⟨y, hy, hp, _⟩
      change y = scopePlan at hp
      subst y
      dsimp only [submitted] at hy
      have cover := hy@row@ 0
      norm_num [scopeInput, scopePlan, scopeParam, Fin.exists_fin_succ,
                Fin.sum_univ_succ, Fin.sum_univ_zero] at cover
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""


def _load_cap(reference, compiled):
    if compiled.get("observe") != "x" or not all(k in reference for k in (
            "d.upperLoad", "d.upperShare", "d.droneTotal", "d.eligible",
            "x.jointLoad", "x.config", "x.assigned", "def fleet ", "def mc ")):
        return None
    rows = compiled.get("feasible", "")
    if not all(k in rows for k in (".config", ".load", ".upperLoad")):
        return None
    return solver_conjunct.projection(rows, r"\.upperLoad\b")


# A single active configuration can support positive values in both
# workload coordinates. The full reference system must certify this joint
# point, including the queue equations and all envelope inequalities.
_LOAD = """
private abbrev scopeParam : GParam := ⟨1, 1⟩
private def scopeInput : WholeReference.Input scopeParam where
  eligible := fun _ _ => true
  pair := fun _ _ _ => false
  arrivalRate := fun _ => 1
  expectedService := fun _ _ => 1 / 2
  service := fun _ _ => 1 / 2
  distance := fun _ _ => 1
  speed := 1
  margin := 1
  droneTotal := 2
  baseLimit := 1
  upperLoad := fun _ _ => 1
  upperShare := fun _ _ => 1

private def workload (k : Fin 2) : ℝ := if k.val = 0 then 1/2 else 1/30

private def scopePlan : WholeReference.Plan scopeParam where
  opened := fun _ => true
  assigned := fun _ _ => true
  config := fun _ k => decide (k.val = 1)
  load := fun _ => workload
  share := fun _ _ => workload
  delay := fun _ _ k => if k.val = 0 then 0 else 1/30
  joint := fun _ _ _ => 0
  jointLoad := fun _ _ _ => 0

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1800000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold scopeParam) (b := submitted scopeParam)
      scopeInput scopePlan ?_ ?_ ?_ (h scopeParam)
    · norm_num [gold, WholeReference.model, scopeInput, scopeParam,
                WholeReference.I, WholeReference.J, Fin.forall_fin_succ,
                Fin.sum_univ_succ, Fin.sum_univ_zero]
    · dsimp only [gold, WholeReference.model]
      ortopia_open h [bit, fleet, mc]
      have activeCount : (Finset.univ.filter (fun k : Fin 2 => k.val = 1)).card = 1 := by
        decide
      norm_num [scopeParam, scopeInput, scopePlan, workload, WholeReference.I,
                WholeReference.J, Fin.forall_fin_succ, Fin.sum_univ_succ,
                Fin.sum_univ_zero, Fin.val_succ, activeCount]
    · rintro ⟨y, hy, hp, _⟩
      change y = scopePlan at hp
      subst y
      dsimp only [submitted] at hy
      have cap := hy@row@ 0
      norm_num [scopeParam, scopeInput, scopePlan, workload] at cap
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""


