import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p

open WholeReference
open scoped BigOperators
open MeasureTheory
open scoped ENNReal

def complete (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  let m := DebtPricingScopes.model .finalSale p
  {m with accepts := fun d => m.accepts d ∧ 0 ≤ d.debt}
theorem debtUnrestricted : ∀ p, PlanGraph.Equivalent (complete p) (submitted p) := by
  intro p
  have ok : ∀ (d : GInput p) (x : GPlan p), (complete p).accepts d →
      ((complete p).feasible d x ↔ (submitted p).feasible d x) := by
    intro d x hd
    let mask (t : Fin p.periods) (w : Fin p.periods → ℝ) : Fin p.periods → ℝ :=
      fun i => if i < t then w i else 0
    have meas : ∀ t, Measurable (mask t) := by
      intro t
      apply measurable_pi_lambda
      intro i
      by_cases hi : i < t
      · simp only [mask,if_pos hi]
        exact measurable_pi_apply i
      · simp only [mask,if_neg hi]
        exact measurable_const
    constructor
    · intro h t
      have hm : @Measurable _ _ (MeasurableSpace.comap (mask t) inferInstance) _
          (x.price t) := (h t).1
      refine ⟨?_,(h t).2,?_⟩
      · intro s hs
        obtain ⟨u,hu,e⟩ := hm hs
        rw [← e]
        exact meas t hu
      · intro w v hwv
        have m : mask t w = mask t v := by
          funext i
          by_cases hi : i < t
          · exact (if_pos hi).trans ((hwv i hi).trans (if_pos hi).symm)
          · simp [mask,hi]
        obtain ⟨u,hu,e⟩ := hm (measurableSet_singleton (x.price t v))
        have z : mask t v ∈ u := by
          change v ∈ mask t ⁻¹' u
          rw [e]
          exact rfl
        have z' : w ∈ mask t ⁻¹' u := show mask t w ∈ u from m.symm ▸ z
        rw [e] at z'
        exact z'
    · intro h t
      refine ⟨?_,(h t).2.1⟩
      intro s hs
      refine ⟨(x.price t) ⁻¹' s,(h t).1 hs,?_⟩
      ext w
      change x.price t (mask t w) ∈ s ↔ x.price t w ∈ s
      rw [(h t).2.2 (mask t w) w (fun i hi => if_pos hi)]
  have price : ∀ (d : GInput p) (x : GPlan p), (complete p).accepts d → (complete p).feasible d x →
      (complete p).value d x = (submitted p).value d x := by
    intro d x hd hx
    let before (w : Fin p.periods → ℝ) (t : Fin p.periods) : ℕ :=
      ∑ i : Fin p.periods, if i < t ∧ x.price i w ≤ w i then 1 else 0
    change (∫⁻ w, ENNReal.ofReal (max 0 ((∑ t : Fin p.periods, x.price t w *
        (↑(d.units - before w t) - ↑(if t.val+1 < p.periods then
          (d.units - before w t) - (if x.price t w ≤ w t then 1 else 0) else
          (d.units - before w t) - (if x.price t w ≤ w t then 1 else 0)))) - d.debt)) ∂d.joint) = _
    unfold submitted
    dsimp only
    apply congrArg (MeasureTheory.lintegral d.joint)
    funext w
    apply congrArg ENNReal.ofReal
    rw [max_comm]
    congr 2
    apply Finset.sum_congr rfl
    intro t _
    simp only [ite_self]
    have count : (∑ i : Fin p.periods, if i.val < t.val ∧ w i ≥ x.price i w then (1:ℝ) else 0)
        = (before w t : ℝ) := by
      simp only [before,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Fin.lt_def,ge_iff_le]
    rw [count]
    simp only [Nat.cast_lt,ge_iff_le]
    by_cases sold : x.price t w ≤ w t
    · by_cases stock : before w t < d.units
      · have step : d.units - before w t = d.units - before w t - 1 + 1 := by omega
        have h := congrArg (fun a : ℕ => (a : ℝ)) step
        simp only [Nat.cast_add,Nat.cast_one] at h
        simp only [sold,stock,ite_true,and_self]
        rw [show (↑(d.units - before w t):ℝ) - ↑(d.units-before w t-1) = 1 by linarith,mul_one]
      · have z : d.units - before w t = 0 := by omega
        simp [stock,z]
    · simp [sold]
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x hx => ⟨x,(ok d x hd).mp hx,rfl,(price d x hd hx).symm⟩
  · intro d hd x hx
    have h := (ok d x hd).mpr hx
    exact ⟨x,h,rfl,price d x hd h⟩

theorem oldCovered (p : GParam) (d : GInput p) (hd : (gold p).accepts d) :
    (complete p).accepts d := ⟨hd.1,hd.2.2⟩
theorem includesEmpty (p : GParam) (d : GInput p) (hd : (complete p).accepts d) :
    (complete p).accepts {d with units := 0} := hd
end
#print axioms debtUnrestricted
#print axioms oldCovered
#print axioms includesEmpty
#check debtUnrestricted

#check includesEmpty

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  exact ⟨(debtUnrestricted p).1, fun d hd => (debtUnrestricted p).2 d (oldCovered p d hd)⟩
#print axioms R13exact
#check R13exact
#check debtUnrestricted
#check oldCovered
#check includesEmpty
