import Flow
import SplitMeasure
import Calc
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology Interval
namespace H19
attribute [local instance] msT brT
set_option autoImplicit false
set_option maxHeartbeats 650000
lemma mass_step (t : ℝ) (n : ℕ) (L : List (ℝ × ℕ)) :
    mass ((t,n)::L) = Real.exp (-t) * t^n / (n.factorial : ℝ) * mass L := by
  simp [mass]
lemma recurse (k n : ℕ) (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (L : List (ℝ × ℕ)) :
    (base {v | joint k b ((t,n+1)::L) v}).toReal =
      ∫ u in b..(b+t), Real.exp (-u) * (base {v | joint (k+1) 0 ((b+t-u,n)::L) v}).toReal := by
  let F := fun u => joint (k+1) 0 ((b+t-u,n)::L)
  have eq : {v | joint k b ((t,n+1)::L) v} =ᵐ[base]
      {v | delay v k ∈ Ioc b (b+t) ∧ F (delay v k) v} := by
    filter_upwards [positive] with v hv
    exact propext (joint_step k n b t L v (hv (k+1)))
  rw [measure_congr eq]
  exact splitMeasure k b (b+t) hb (le_add_of_nonneg_right ht) F
    (step_meas k n b t L) (fun _ => avoid k (k+1) (Nat.lt_succ_self k) _ _)
theorem jointLaw : JointLaw := by
  intro L
  induction L with
  | nil =>
    intro _ k b hb
    simpa [joint,mass] using first k b hb
  | cons z L tail =>
    obtain ⟨t,n⟩ := z
    intro h
    have ht : 0 ≤ t := h (t,n) (by simp)
    have hs : ∀ u ∈ L, (0:ℝ) ≤ u.1 := fun u hu => h u (List.mem_cons_of_mem _ hu)
    clear h
    induction n generalizing t with
    | zero =>
      intro k b hb
      have e : {v | joint k b ((t,0)::L) v} = {v | joint k (b+t) L v} :=
        Set.ext (joint_zero k b t ht hb L)
      rw [e,tail hs k _ (add_nonneg hb ht),mass_step,neg_add,Real.exp_add]
      simp [mul_assoc]
    | succ n ih =>
      intro k b hb
      rw [recurse _ _ _ _ hb ht,mass_step]
      refine Eq.trans ?_ (integrateStep b t (mass L) hb ht n)
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (le_add_of_nonneg_right ht)] at hu
      have v := ih (b+t-u) (sub_nonneg.mpr hu.2) (k+1) 0 le_rfl
      dsimp only
      rw [v,mass_step,neg_zero,Real.exp_zero,one_mul]
end H19
end
#print axioms H19.jointLaw
#check H19.jointLaw
