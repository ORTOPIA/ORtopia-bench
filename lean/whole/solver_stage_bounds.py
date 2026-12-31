"""Separate public schedules using differences in assignment and stage bounds.

A direct trip from the initial to the terminal depot has two endpoint
assignments on one vehicle and none on the other. Use only a legal arc.
Lean checks every reference constraint and excludes all candidate lifts
using the selected row. No test of the objective or submitted domain is
needed for a missing public plan.
"""
from whole import solver_conjunct
from whole.open_helpers import TACTIC


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum",
           "Mathlib.Tactic.Ring", "Mathlib.Tactic.Linarith")


def _endpoint_bound(reference, compiled):
    if compiled.get("observe") != "x" or not all(s in reference for s in (
            "charges : Nat", "vehicles : Nat", "abbrev Visit ", "abbrev N ",
            "x.vehicle", "x.drives", "x.before", "d.loadCap", "d.batteryCap",
            "def depot ", "def finish ", "def chargeDuration ")):
        return None
    # A projection, never text from the submission, enters the proof.
    return solver_conjunct.projection(compiled.get("feasible", ""),
                                      r"\.vehicle\b.*\.vehicle\b.*≥.*\.drives\b")


def applicable(reference, compiled):
    return _endpoint_bound(reference, compiled) is not None or _turnaround(reference, compiled)


def source(reference, compiled):
    if _turnaround(reference, compiled):
        return _TURN
    row = _endpoint_bound(reference, compiled)
    if row is None:
        raise ValueError("No endpoint implication found")
    return TACTIC + _ROUTE.replace("@row@", row)


_ROUTE = """
open WholeReference
private abbrev stage : GParam := ⟨0, 0, 2⟩

private def stageData : Input stage where
  distance := fun _ _ => 0
  transit := fun _ _ => 0
  consumption := fun _ _ => 0
  service := fun _ => 0
  loadChange := fun _ => 0
  earliest := fun _ => 0
  latest := fun _ => 1
  loadCap := 1
  batteryCap := 1
  chargeTime := 0
  bigM := 1
  physicalCustomer := fun _ => 0
  physicalCharger := fun _ => 0
  distanceWeight := 1
  waitWeight := 1

private def depotEdge : N stage → N stage → Bool
  | .inl false, .inl true => true
  | _, _ => false

private def directTrip : Plan stage where
  drives := depotEdge
  before := depotEdge
  vehicle := fun _ k => decide (k.val = 0)
  load := fun _ => 0
  battery := fun _ => 0
  arrival := fun _ => 0
  start := fun _ => 0

private theorem noStop (i : Visit stage) : False := by
  rcases i with v | c
  · exact Fin.elim0 v.1
  · exact Fin.elim0 c

private theorem visitAll (P : Visit stage → Prop) : (∀ v, P v) ↔ True :=
  ⟨fun _ => trivial, fun _ v => (noStop v).elim⟩

private theorem customerAll (P : I stage × Bool → Prop) : (∀ a, P a) ↔ True :=
  ⟨fun _ => trivial, fun _ a => Fin.elim0 a.1⟩

private theorem nodeAll (P : N stage → Prop) :
    (∀ i, P i) ↔ P (.inl false) ∧ P (.inl true) := by
  refine ⟨fun h => ⟨h _, h _⟩, ?_⟩
  rintro ⟨ha, hb⟩ (b|v)
  · cases b
    · exact ha
    · exact hb
  · exact (noStop v).elim

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1600000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold stage) (b := submitted stage)
      stageData directTrip ?_ ?_ ?_ (h stage)
    · norm_num [gold, WholeReference.model, stageData]
    · dsimp only [gold, WholeReference.model]
      ortopia_open h [bit, depot, finish, chargeDuration]
      simp only [nodeAll, visitAll, customerAll]
      have count : (Finset.univ.filter (fun k : Fin 2 => k.val = 0)).card = 1 := by
        decide
      norm_num [stageData, directTrip, depotEdge, stage, I, F, K,
                Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
                Fin.val_succ, count]
    · rintro ⟨y, hy, hp, _⟩
      change y = directTrip at hp
      subst y
      dsimp only [submitted] at hy
      have clash := hy@row@ (.inl false) (.inl true) (by simp) 1
      norm_num [directTrip, depotEdge, stage, K] at clash
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""


def _turnaround(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "(Prod.fst x)"
            and all(s in reference for s in ("extraTrains : Nat", "levels : SectionIdx",
                "def timetable ", "d.lower s (x.level", "run d x 4", "def energies "))
            and all(s in rows for s in (".lower", ".transfer", ".runControl", ".dwellControl",
                ".plannedDwell", ".firstArrival", "Prod.snd x", "≠", "600")))


# Use six trains and constant passenger data, not a smaller horizon. Timing
# is affine, all passengers and flows vanish, and batteries stay at 250.
# The single level on section 4 starts above the hard turnaround maximum.
_TURN = """
open WholeReference

private abbrev trainParam : GParam := ⟨5, fun _ => 1⟩

private def trainData : Input trainParam where
  running := fun _ _ => 340
  plannedDwell := fun _ _ => 20
  plannedDepart := fun s i => 300 * (i.val : ℝ) + 360 * (s.val : ℝ) + 20
  runNoise := fun _ _ => 0
  dwellNoise := fun _ _ => 0
  rate := fun _ _ => 0
  fraction := fun _ _ => 0
  firstArrival := fun i => 300 * (i.val : ℝ)
  preceding := fun s => 360 * (s.val : ℝ) + 20 - 300
  lower := fun s _ => if s.val = 4 then 601 else 0
  tractionCoef := fun _ _ => 0
  brakeCoef := fun _ _ => 0
  acceleration := fun _ _ => 0
  deceleration := fun _ _ => 0

private def controls : Plan trainParam where
  runControl := fun _ _ => 0
  dwellControl := fun _ _ => 0
  transfer := fun _ _ _ => 0

-- The private trace is only a lift. Its values must satisfy all submitted
-- equations. In particular, 50 * 360 / 3600 = 5 for each arrival increment.
private def stageTrace (a : ℕ) (i : Fin 6) (s : Fin 10) : ℝ :=
  let arrive := 300 * (i.val : ℝ) + 360 * (s.val : ℝ)
  if a = 0 then arrive else
  if a = 1 then arrive + 20 else
  if a = 2 then 20 else
  if a = 3 then 300 else
  if a = 17 ∨ a = 19 ∨ a = 21 then 250 else
  if a = 22 then (if s.val = 0 then 0 else 5) else
  if a = 23 then 340 else 0

private theorem singleLevel (P : Fin 1 → Prop) : (∀ i, P i) ↔ P 0 := by
  refine ⟨fun h => h 0, ?_⟩
  intro h i
  rw [Subsingleton.elim i 0]
  exact h

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 4800000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a := gold trainParam) (b := submitted trainParam)
      trainData (controls, stageTrace) ?_ ?_ ?_ (h trainParam)
    · dsimp only [gold, WholeReference.model]
      constructor
      · intro s j
        norm_num [trainData]
      · intro s
        refine ⟨by decide, ?_, ?_⟩
        · intro i j hij
          have he : i = j := Subsingleton.elim (α := Fin 1) i j
          exact (ne_of_lt hij he).elim
        · intro a
          norm_num [trainData]
    · dsimp only [submitted]
      repeat' apply And.intro
      all_goals
        intros
        norm_num [stageTrace, trainData, controls, trainParam, Fin.coe_castSucc,
                  Fin.val_succ, Fin.sum_univ_one, singleLevel, *]
      all_goals repeat' apply And.intro
      all_goals solve
        | exact mul_nonneg (by norm_num) (le_max_left _ _)
        | (ring_nf <;> norm_num)
        | (intros; simp [*] <;> ring)
        | (split <;> norm_num)
        | linarith
    · rintro ⟨y, hy, _, _⟩
      dsimp only [gold, WholeReference.model] at hy
      have lower := (hy.1.2.1 (4 : SectionIdx) 0).2.2.2.1
      have upper := (hy.1.2.2.1 0).2
      have clash := le_trans lower upper
      have ix : (4 : SectionIdx).val = 4 := by decide
      norm_num [trainData, ix] at clash
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""

