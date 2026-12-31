"""Check extra bounds on staged ordering and facility decisions.

An unrestricted optimization branch may permit an order above the cap
imposed by the submitted trajectory. The comparison uses a reachable
observation in a one-period model. No conclusion follows from the
selector alone. The facility probe separately tests a site selected with
zero installed units in a network without traffic. Lean checks each input,
the entire reference feasibility claim and the contradictory submitted row.
"""

from whole import solver_conjunct


IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin",
           "Mathlib.Tactic.NormNum")


def _path(reference, compiled):
    if compiled.get("observe") != "(Prod.fst x)":
        return None
    if not all(k in reference for k in (
            "structure Observation", "def trace ", "def implements ",
            "leadPred", "grid", "epochLength", "evaluateLearning",
            "d.upper", "d.capacity", "d.demand", "d.mass", "d.task")):
        return None
    rows = compiled.get("feasible", "")
    if not all(k in rows for k in (
            ".upper", ".opening", ".receipt", ".pipeline", ".capacity")):
        return None
    return solver_conjunct.projection(rows, r"\.pipeline\b")


def _site(reference, compiled):
    if compiled.get("observe") != "(Prod.fst x)":
        return None
    if not all(k in reference for k in (
            "def installs ", "def design ", "def routes ", "def stable ",
            "def inflow ", "def backward ", "d.errors", "d.limit",
            "x.built", "x.units", "x.toPlan")):
        return None
    rows = compiled.get("feasible", "")
    if not all(k in rows for k in (".built", ".units", ".limit")):
        return None
    return solver_conjunct.projection(rows, r"\.limit\b")


def applicable(reference, compiled):
    return _path(reference, compiled) is not None or _site(reference, compiled) is not None


def source(reference, compiled):
    projection = _path(reference, compiled)
    if projection is not None:
        return _STAGE.replace("@trajectory@", projection)
    projection = _site(reference, compiled)
    if projection is not None:
        return _SITE.replace("@installation@", projection)
    raise ValueError("Expected a stage trajectory or site installation constraint")


_STAGE = r"""
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open scoped BigOperators

private abbrev stagePoint : WholeReference.Parameter := ⟨1, 0, 1⟩

private def stageData : WholeReference.Input stagePoint where
  task := .optimize
  demand := fun _ => 2
  capacity := fun _ => 1
  mass := fun _ => 1
  upper := 1
  holding := 1
  lost := 1
  epochConstant := 1
  burn := 2
  epochLength := fun _ => 3

private def stagePolicy : WholeReference.Plan stagePoint := fun _ => 2

private def stageOpening : WholeReference.Observation stagePoint :=
  ⟨0, fun _ => 0, 0⟩

private theorem observedOrder :
    (gold stagePoint).observe stageData stagePolicy [stageOpening] = 2 := by
  have reachable : ∃ os : List (WholeReference.O stagePoint),
      0 < os.length ∧ os.length ≤ WholeReference.horizon stagePoint ∧
      [stageOpening] = WholeReference.trace stageData stagePolicy os [] 0 (fun _ => 0) := by
    refine ⟨[0], by decide, by decide, ?_⟩
    norm_num [WholeReference.trace, stageData, stageOpening]
  dsimp only [gold, WholeReference.model]
  rw [if_pos reachable] <;> rfl

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2200000 =>
    apply Pilot.Finding.different
    intro equiv
    refine PlanGraph.refOnly (a := gold stagePoint) (b := submitted stagePoint)
      stageData stagePolicy ?_ ?_ ?_ (equiv stagePoint)
    · norm_num [gold, WholeReference.model, stageData, stagePoint, WholeReference.O,
                Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    · simp [gold, WholeReference.model, stageData]
    · rintro ⟨y, hy, hp, _⟩
      have chosen := congrFun hp [stageOpening]
      rw [observedOrder] at chosen
      dsimp only [submitted] at chosen hy
      have path := hy@trajectory@ (fun _ => 0)
      obtain ⟨hist, initial, empty, steps⟩ := path
      have one := steps 0 (by decide)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, upper,
              ⟨obs, opening, receipt, pipe, appendObs, matchesOrder⟩, _⟩ := one
      have zeroOpen : obs.opening = 0 := opening.trans initial
      have zeroReceipt : obs.receipt = 0 := by
        simpa [stageData, stagePoint, Fin.sum_univ_succ, Fin.sum_univ_zero,
               min_eq_left (zero_le_one : (0 : ℝ) ≤ 1)] using receipt
      have zeroPipe : obs.pipeline = fun _ => 0 := by
        funext j
        have hj : j = 0 := Subsingleton.elim (α := Fin 1) j 0
        subst j
        simpa [stagePoint, WholeReference.lead] using pipe (0 : Fin 1)
      have same : obs = stageOpening := by
        cases obs
        simp only [stageOpening, WholeReference.Observation.mk.injEq]
        exact ⟨zeroOpen, zeroPipe, zeroReceipt⟩
      have firstHistory : hist 1 = [stageOpening] := by
        simpa [empty, same] using appendObs
      rw [matchesOrder, firstHistory, chosen] at upper
      norm_num [stageData] at upper
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""


_SITE = r"""
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

private abbrev sitePoint : WholeReference.Parameter := ⟨1, 0, 0, 0, 0, Fin.elim0⟩

private def siteAtom : WholeReference.Arc sitePoint → ℝ := fun _ => 0

private def siteData : WholeReference.Input sitePoint where
  edge := Fin.elim0
  od := Fin.elim0
  market := Fin.elim0
  point := fun r => Fin.elim0 r
  link := fun r => Fin.elim0 r
  length := Fin.elim0
  free := Fin.elim0
  capacity := Fin.elim0
  center := Fin.elim0
  electric := Fin.elim0
  risk := Fin.elim0
  demand := Fin.elim0
  mu := fun _ => 1
  siteCost := fun _ => 1
  equipment := fun _ => 1
  limit := fun _ => 1
  alpha := 0
  maxFlow := 1
  valueTime := 1
  coCost := 1
  phi := 1
  errors := MeasureTheory.Measure.dirac siteAtom

private def siteChoice : WholeReference.Decision sitePoint where
  toPlan := { built := fun _ => true, units := fun _ => 0,
              active := Fin.elim0, flow := Fin.elim0 }
  charge := fun r => Fin.elim0 r

private theorem siteAdmission : WholeReference.domain siteData := by
  refine ⟨fun r => Fin.elim0 r, fun a => Fin.elim0 a, ?_,
          fun w => Fin.elim0 w, fun c => Fin.elim0 c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ => zero_lt_one
  · exact zero_le_one
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one
  · exact MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ siteAtom)
  · intro t
    -- The empty product law is a unit point mass on the empty vector.
    have hm : siteAtom ∈ {e : WholeReference.Arc sitePoint → ℝ | ∀ a, e a ≤ t a} :=
      fun a => Fin.elim0 a
    apply (MeasureTheory.Measure.dirac_apply_of_mem hm).trans
    symm
    apply Finset.prod_eq_one
    intro a _
    exact Fin.elim0 a

private theorem siteFeasible : (gold sitePoint).feasible siteData siteChoice := by
  dsimp only [gold, WholeReference.model]
  refine ⟨⟨?_, fun r => Fin.elim0 r⟩,
          ⟨fun r => Fin.elim0 r, fun w => Fin.elim0 w⟩,
          ?_, fun r => Fin.elim0 r, ?_⟩
  · intro n
    exact Nat.zero_le _
  · intro f _
    have hf : siteChoice.flow = f := by
      funext r
      exact Fin.elim0 r
    rw [hf] <;> exact le_rfl
  · intro n
    left
    unfold WholeReference.inflow
    exact Finset.sum_eq_zero (fun r _ => Fin.elim0 r)

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1800000 =>
    apply Pilot.Finding.different
    intro equiv
    refine PlanGraph.refOnly (a := gold sitePoint) (b := submitted sitePoint)
        siteData siteChoice siteAdmission siteFeasible ?_ (equiv sitePoint)
    rintro ⟨y, hy, hp, _⟩
    dsimp only [submitted, gold, WholeReference.model] at hp
    dsimp only [submitted] at hy
    have lower := (hy@installation@ 0).1
    rw [hp] at lower
    norm_num [siteChoice] at lower
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
