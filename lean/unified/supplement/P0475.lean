import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import Submission
set_option linter.unusedVariables false
set_option maxRecDepth 3600



/- Public-plan recovery only. As in the official verifier, the input
   assumptions come exclusively from the reference. No submitted
   input-side theory is inferred or certified. -/
namespace EquilibriumRecovery
open WholeReference ModelJudge
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3800000

variable {p : Parameter}

private def residual (d : Input p) (q : Retail p) (w : Product p → ℝ)
    (j : Store p) (g : Product p) : ℝ :=
  w g / (1 - d.risk j * d.sigma) - d.intercept j g +
    ∑ r, ∑ h, (d.sensitivity j g r h +
      if j = r then d.sensitivity j g j h else 0) * q r h

private theorem residual_eq (d : Input p) (q : Retail p) (w : Product p → ℝ)
    (j : Store p) (g : Product p) :
    residual d q w j g = w g / (1 - d.risk j * d.sigma) - d.intercept j g +
      matrix d q j g := by
  unfold residual matrix
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro h _
  by_cases e : j = r
  · subst r
    simp [two_mul]
  · simp [e, Ne.symm e]

private def responds (d : Input p) (q : Retail p) (w : Product p → ℝ) :=
  ∀ j g, 0 ≤ q j g ∧ 0 ≤ residual d q w j g ∧ q j g * residual d q w j g = 0

private theorem block (d : Input p) (x : Plan p) :
    feasibleBlock d x ↔ (∀ i g, 0 ≤ x.production i g) ∧
      (∀ g, (∑ i, x.production i g) = ∑ j, x.orders j g) ∧
      responds d x.orders x.wholesale := by
  simp only [feasibleBlock, responds, residual_eq]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun _ =>
    forall_congr' fun _ => and_left_comm))

private def deviation (x : Plan p) (i : Maker p) (z : Product p → ℝ)
    (q : Retail p) (w : Product p → ℝ) : Plan p :=
  ⟨fun k => if k = i then z else x.production k,q,w⟩

private theorem total (y : Plan p) (i : Maker p) (g : Product p) :
    (∑ k, y.production k g) =
      y.production i g + ∑ k, if k ≠ i then y.production k g else 0 := by
  calc
    _ = ∑ k, ((if k = i then y.production k g else 0) +
        (if k ≠ i then y.production k g else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k = i <;> simp [h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem others (x y : Plan p) (i : Maker p)
    (hx : ∀ k, k ≠ i → ∀ g, x.production k g = y.production k g)
    (g : Product p) :
    (∑ k, if k ≠ i then x.production k g else 0) =
    (∑ k, if k ≠ i then y.production k g else 0) := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k ≠ i
  · simp only [if_pos h, hx k h]
  · simp only [if_neg h]

/-- The supplied GLM equilibrium constraints are equivalent to the full
    unilateral-deviation formulation, even before restricting the inputs. -/
theorem sameEquilibria (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  change (model p).feasible d x ↔
    ((∀ i g, 0 ≤ x.production i g) ∧ (∀ j g, 0 ≤ x.orders j g)) ∧
    (∀ g, (∑ i, x.production i g) = ∑ j, x.orders j g) ∧
    responds d x.orders x.wholesale ∧
    ∀ i (z : Product p → ℝ) (q : Retail p) (w : Product p → ℝ),
      ((∀ g, 0 ≤ z g) ∧ (∀ g, z g + (∑ k, if k ≠ i then x.production k g else 0)
                               = ∑ j, q j g) ∧ responds d q w) →
      (∑ g, (w g - d.cost i g) * z g) ≤ profit d x i
  constructor
  · rintro ⟨hx,hopt⟩
    obtain ⟨hp,hc,hr⟩ := (block d x).mp hx
    refine ⟨⟨hp, fun j g => (hr j g).1⟩,hc,hr,?_⟩
    intro i z q w h
    let y := deviation x i z q w
    have hi : y.production i = z := by simp [y, deviation]
    have hk (k) (hne : k ≠ i) (g) : x.production k g = y.production k g := by
      simp [y, deviation, hne]
    have hy : feasibleBlock d y := by
      apply (block d y).mpr
      refine ⟨?_,?_,h.2.2⟩
      · intro k g
        by_cases hki : k = i
        · rw [hki,hi]
          exact h.1 g
        · rw [← hk k hki g]
          exact hp k g
      · intro g
        rw [total y i g, hi, ← others x y i hk g]
        exact h.2.1 g
    have o := hopt i y hy hk
    unfold profit at o
    rw [hi] at o
    exact o
  · rintro ⟨⟨hp,_⟩,hc,hr,hopt⟩
    refine ⟨(block d x).mpr ⟨hp,hc,hr⟩,?_⟩
    intro i y hy hfixed
    obtain ⟨hp',hc',hr'⟩ := (block d y).mp hy
    apply hopt i (y.production i) y.orders y.wholesale
    refine ⟨hp' i,?_,hr'⟩
    intro g
    rw [others x y i hfixed g, ← total y i g]
    exact hc' g

/-- Recover the public profit report from the plan, without changing
    any submitted decision, feasibility condition or optimization sense. -/
def report (p : Parameter) : Model (Input p) (Plan p) (Value p) :=
  { submitted p with value := fun d x => profit d ((submitted p).observe d x) }

theorem sameReportedGraph (p : Parameter) : PlanGraph.Equivalent (model p) (report p) := by
  refine ⟨rfl, ?_⟩
  intro d _hd plan value
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,(sameEquilibria d x).mp hx,hp,hv⟩
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,(sameEquilibria d x).mpr hx,hp,hv⟩

theorem originalOutput (d : Input p) (x : Plan p) (i : Maker p) :
    (submitted p).value d x i = 0 := rfl

end
end EquilibriumRecovery
#print axioms EquilibriumRecovery.sameEquilibria
#print axioms EquilibriumRecovery.sameReportedGraph
#print axioms EquilibriumRecovery.originalOutput




namespace EquilibriumRecovery
open WholeReference ModelJudge
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2500000

abbrev single : Parameter := ⟨1,1,1⟩
abbrev d0 : Input single :=
  ⟨fun _ _ => 0, fun _ _ => 4, fun _ _ _ _ => 1, fun _ => 0, 0⟩
abbrev x0 : Plan single := ⟨fun _ _ => 1,fun _ _ => 1,fun _ => 2⟩

theorem legitimate : (model single).accepts d0 := by
  refine ⟨Nat.zero_lt_one,Nat.zero_lt_one,Nat.zero_lt_one,le_refl 0,?_,?_⟩
  · intro j
    norm_num [d0]
  · rintro z ⟨j,g,nz⟩
    have ej : j = 0 := Subsingleton.elim _ _
    have eg : g = 0 := Subsingleton.elim _ _
    rw [ej,eg] at nz
    simp [matrix,d0,single,Store,Product,Fin.sum_univ_one]
    nlinarith [sq_pos_of_ne_zero nz]

theorem equilibrium : (model single).feasible d0 x0 := by
  constructor
  · norm_num [feasibleBlock,x0,d0,single,matrix,Maker,Store,Product,Fin.sum_univ_one]
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    norm_num
  · intro i y hy _hfixed
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have balance := hy.2.1 0
    have comp := (hy.2.2 0 0).2.2
    simp [x0,d0,single,matrix,Maker,Store,Product,Fin.sum_univ_one,profit] at balance comp ⊢
    rw [balance]
    rcases comp with hz|hz
    · norm_num [hz]
    have hh := congrArg (fun a : ℝ => a * y.orders 0 0) hz
    dsimp only at hh
    nlinarith [sq_nonneg (y.orders 0 0 - 1)]

theorem originalMismatch : ¬ PlanGraph.Equivalent (model single) (submitted single) := by
  intro h
  have ha := (h.2 d0 legitimate x0 (profit d0 x0)).mp ⟨x0,equilibrium,rfl,rfl⟩
  obtain ⟨y,_,_,hv⟩ := ha
  have eq : (0:ℝ) = profit d0 x0 0 := congrFun hv 0
  norm_num [profit,d0,x0,single,Product,Fin.sum_univ_one] at eq
end
end EquilibriumRecovery
#print axioms EquilibriumRecovery.originalMismatch
