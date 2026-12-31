import StrictExtension
import Submission
import PlanGraph
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/- A one-point design space, zero calls, no initial observation, and the
degenerate Gaussian process with constant mean 1 and zero covariance.
All recommendations coincide. Under the submitted objective P even
pathwise regret is zero, whereas the required realised value is one. -/
namespace SingletonRegret
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

private def p : Parameter := ⟨1,0⟩
private abbrev Point := Fin p.nDim → ℝ
private def center : Point := fun _ => 0
private def psd (domain : Point → Prop) (k : Point → Point → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Point) (_ : ∀ i, domain (x i)) (a : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, a i * k (x i) (x j) * a j
private def d : Input p where
  inDomain := fun x => x = center
  response := fun _ => 1
  priorMean := fun _ => 1
  covariance := fun _ _ => 0
  observed := Fin.elim0
  measured := Fin.elim0
  budget := 0
  batchSize := 1
  project := fun _ => center
  positiveSemidefinite := psd

private def terminal : Plan p := ⟨center⟩
theorem referenceInput : (WholeReference.model p).accepts d := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨rfl, ?_⟩
    intro y hy
    change y = center at hy
    subst y
    exact le_rfl
  · change psd (fun x => x = center) (fun _ _ => 0)
    intro n x _ a
    simp
  · intro x y _
    rfl
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i

end
end SingletonRegret
#print axioms SingletonRegret.referenceInput

/- The budget and the number of hidden policy choices need not be zero.
Averaging any number of zero terminal regrets still gives zero. -/
namespace Manuscript
open SingletonRegret WholeReference
noncomputable section
def test (k : Nat) : Input p := { d with budget := k }
theorem valid (k : Nat) : (model p).accepts (test k) := referenceInput
theorem available (k : Nat) : PlanGraph.Reachable (model p) (test k) terminal 1 :=
  ⟨terminal,rfl,rfl,rfl⟩

abbrev Models := ∀ q : GParam, ModelJudge.Model (GInput q) (GPlan q) (GValue q)
-- Preserve the submitted expectation of simple regret. Both the hidden
-- response and the averaging operation may depend on the policy.
def Preserves (s : Models) : Prop :=
  ∀ q : GParam, ∀ e : GInput q, (model q).accepts e →
    ∀ x : (s q).Raw e, (s q).feasible e x →
      ∃ (Ω : Type) (chosen best : Ω → (Fin q.nDim → ℝ))
        (f : Ω → (Fin q.nDim → ℝ) → ℝ) (avg : (Ω → ℝ) → ℝ),
        avg (fun _ => 0) = 0 ∧
        (∀ w, e.inDomain (chosen w) ∧ e.inDomain (best w)) ∧
        (s q).value e x = avg (fun w => f w (chosen w) - f w (best w))

theorem rejected : ¬ ∃ s : Models,
    (∀ q, PlanGraph.Equivalent (model q) (s q)) ∧ Preserves s := by
  rintro ⟨s,eq,pay⟩
  obtain ⟨x,hx,_,hv⟩ := ((eq p).2 (test 1) (valid 1) _ _).mp (available 1)
  obtain ⟨Ω,a,b,f,avg,h0,inside,loss⟩ := pay p (test 1) (valid 1) x hx
  have same (w : Ω) : a w = b w := by
    have h : a w = center ∧ b w = center := inside w
    exact h.1.trans h.2.symm
  rw [show (fun w => f w (a w) - f w (b w)) = (fun _ => (0 : ℝ)) from
       funext (fun w => by rw [same, sub_self]), h0] at loss
  exact one_ne_zero (hv.symm.trans loss)
end
end Manuscript
#print axioms Manuscript.valid
#print axioms Manuscript.available
#print axioms Manuscript.rejected
