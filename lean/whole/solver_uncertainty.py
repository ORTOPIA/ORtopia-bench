"""Distinguish nonnegative accumulated variance from nonnegative increments.

A two-step trajectory visits an old feature and then the training feature.
The reference permits a signed noise parameter whenever the supplied Gram
inverse is valid. The first increment covers the loss in the second step.
This tests the public input domain, not the plausibility of a noise model.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Data.Complex.Exponential",
           "Mathlib.Tactic.FinCases", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return (compiled.get("observe") == "x"
            and compiled.get("raw_type") in ("(GPlan p)", "(WholeReference.Plan p)")
            and all(t in reference for t in ("def exponential", "def normalQuantile", "def uncertainty",
                                             "def lag", "x.variance t.succ", "inverse (gram d)"))
            and all(t in rows for t in (".kernelScale", ".gramInverse", "≥", "∑")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected an accumulated kernel variance and a direct acceleration plan")
    return _PROOF


_PROOF = """
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators

private abbrev point : GParam := ⟨0,2,1⟩

private def data : Input point where
  dt := 1
  accelWeight := 1
  leadWeight := 1
  followWeight := 1
  safeDistance := 0
  probability := 1/2
  quantile := 0
  loSpeed := 0
  hiSpeed := 0
  loAccel := 0
  hiAccel := 0
  startPos := fun _ => 0
  startSpeed := fun _ => 0
  reference := fun _ => 0
  humanPos := 0
  humanSpeed := 0
  oldHuman := fun _ => 1
  oldLast := fun _ => 1
  ar := fun _ => 0
  exogenous := fun _ => 0
  sample := fun _ _ => 0
  discrepancy := fun _ => 0
  kernelScale := 1
  noiseVariance := -1/3
  metric := fun i j => if i = j then 1 else 0
  metricInverse := fun i j => if i = j then 1 else 0
  gramInverse := fun _ _ => 3/2

private def series (x : ℝ) :=
  Set.range fun n : Nat => ∑ k ∈ Finset.range n, x^k / (k.factorial:ℝ)

private theorem upper (x : ℝ) (hx : 0 ≤ x) (r : ℝ) (hr : r ∈ series x) : r ≤ Real.exp x := by
  rcases hr with ⟨n,rfl⟩
  exact Real.sum_le_exp_of_nonneg hx n

private theorem expZero : exponential 0 = 1 := by
  unfold exponential
  rw [if_neg (lt_irrefl _), abs_zero]
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    intro r hr
    simpa using upper 0 le_rfl r hr
  · apply le_csSup (show BddAbove (series 0) from ⟨_, upper 0 le_rfl⟩)
    exact ⟨1,by norm_num⟩

private theorem expNegative : 0 ≤ exponential (-1) ∧ exponential (-1) ≤ 1/2 := by
  have h : 2 ≤ sSup (series 1) := by
    apply le_csSup (show BddAbove (series 1) from ⟨_, upper 1 zero_le_one⟩)
    exact ⟨2, by norm_num [Finset.sum_range_succ]⟩
  unfold exponential
  rw [if_pos (by norm_num), abs_neg, abs_one, ← one_div]
  exact ⟨one_div_nonneg.mpr (le_trans (by norm_num) h),
         one_div_le_one_div_of_le (by norm_num) h⟩

private def firstStep : ℝ := 1 - exponential (-1)*(3/2)*exponential (-1)

private theorem cushion : 1/2 ≤ firstStep := by
  unfold firstStep
  obtain ⟨hl,hu⟩ := expNegative
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]

private def plan : Decision point where
  accel := fun _ _ => 0
  pos := fun _ _ => 0
  speed := fun _ _ => 0
  nominalHuman := fun _ => 0
  mean := fun _ => 0
  variance := fun t => if t.val = 0 then 0 else if t.val = 1 then firstStep else firstStep-1/2

private theorem accepted : (gold point).accepts data := by
  refine ⟨by decide, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num [data],
    by norm_num [data], ?_, ?_, ?_, ?_⟩
  · unfold normalQuantile
    intro pi partialSum e he
    refine ⟨0, fun k _ => ?_⟩
    simpa [partialSum,data] using he
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [data,Fin.sum_univ_succ]
  · intro i j
    have eq : i = j := Subsingleton.elim _ _
    subst j
    change Fin 1 at i
    fin_cases i
    norm_num [gram,kernel,data,point,Fin.sum_univ_succ,expZero]
  · norm_num [data]

private theorem feasible : (gold point).feasible data plan := by
  refine ⟨fun _ => ⟨rfl,rfl⟩, rfl, by norm_num [plan], ?_, ?_, ?_⟩
  · intro t c
    norm_num [data,plan]
  · intro t
    constructor
    · have hp := cushion
      simp only [plan]
      split_ifs <;> linarith
    · norm_num [data,plan]
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c
      norm_num [data,plan]
    · norm_num [data,plan]
    · norm_num [data,plan,prediction]
    · change Fin 2 at t
      fin_cases t <;>
        norm_num [plan,point,uncertainty,lag,Sample,kernel,firstStep,data,Fin.sum_univ_succ,expZero] <;>
        exact sub_eq_add_neg _ _

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 980000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold point) (b := submitted point) data plan accepted feasible ?_ (h point)
    rintro ⟨y, hy, hp, _⟩
    change y = plan.accel at hp
    subst y
    first
    | have bad := hy.2.2.2.2.2 (1 : T point)
      norm_num [data,plan,point,Car,Sample,T,Fin.sum_univ_succ,Nat.rec] at bad
      done
    | have bad := hy.2 (1 : T point)
      norm_num [data,plan,point,Car,Sample,T,Fin.sum_univ_succ,Nat.rec] at bad
      done
    | have bad := hy.1 (1 : T point)
      norm_num [data,plan,point,Car,Sample,T,Fin.sum_univ_succ,Nat.rec] at bad
      done
    | have bad := hy (1 : T point)
      norm_num [data,plan,point,Car,Sample,T,Fin.sum_univ_succ,Nat.rec] at bad
      done
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
