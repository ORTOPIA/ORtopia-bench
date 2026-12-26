import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Analysis.SpecialFunctions.Pow.Real
open scoped BigOperators
namespace Discount
variable {p : GParam}

/-- Real powers except at the one point whose convention is external
    to the paper. No default for 0^0 is chosen. -/
def weight (w00 a t : ℝ) : ℝ :=
  if a = 0 ∧ t = 0 then w00 else a ^ t

theorem instant (w00 : ℝ) : weight w00 0 0 = w00 := by simp [weight]
theorem elapsed (w00 t : ℝ) (ht : 0 < t) : weight w00 0 t = 0 := by
  simp [weight,ht.ne',Real.zero_rpow ht.ne']

theorem positive (w00 a t : ℝ) (ha : 0 < a) : weight w00 a t = a ^ t := by
  simp [weight,ha.ne']

def realize (w00 : ℝ) (d : GInput p) : GInput p :=
  {d with powReal := weight w00}

/-- Action, state recursion, horizon, and event laws are untouched. -/
def interpret (w00 : ℝ) (m : ModelJudge.Model (GInput p) (GPlan p) (GValue p)) :
    ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => m.Raw (realize w00 d)
  accepts := fun d => m.accepts (realize w00 d)
  feasible := fun d => m.feasible (realize w00 d)
  observe := fun d => m.observe (realize w00 d)
  value := fun d => m.value (realize w00 d)
  sense := m.sense

theorem domain (w00 : ℝ) (d : GInput p) :
    (interpret w00 (gold p)).accepts d ↔ (gold p).accepts d := Iff.rfl

theorem both (w00 a t : ℝ) :
    (if a = 0 ∧ t > 0 then 0 else weight w00 a t) = weight w00 a t := by
  split
  · rename_i h
    rw [h.1,elapsed w00 t h.2]
  · rfl

theorem cost (w00 : ℝ) (d : GInput p) (x : GPlan p) :
    (gold p).value (realize w00 d) x = (submitted p).value (realize w00 d) x := by
  simp only [gold,WholeReference.model,submitted,realize,mul_ite,mul_one,mul_zero,both]
  <;> rfl

theorem count {n : Nat} (f : Fin n → Nat) (b : Prop) [Decidable b] :
    ((∑ i, f i) = (if b then 1 else 0)) ↔
      ((∑ i, (f i : ℝ)) = (if b then 1 else 0)) := by
  rw [← Nat.cast_sum]
  have cast : (↑(if b then (1 : Nat) else 0) : ℝ) = (if b then 1 else 0) := by
    by_cases h : b <;> simp [h]
  rw [← cast]
  exact Nat.cast_inj.symm

theorem feasible (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · intro hx
    refine ⟨fun s i j => ?_, fun s i => (count (x.route s i) (d.finishHospital s i)).mp (hx s i).2⟩
    have h := (hx s i).1 j
    omega
  · rintro ⟨h,k⟩ s i
    refine ⟨fun j => ?_,(count (x.route s i) (d.finishHospital s i)).mpr (k s i)⟩
    have a := h s i j
    omega

end Discount

/-- Each external convention gives the same two graphs, even when the
    discount is zero and the process makes several instantaneous transitions. -/
theorem effective (p : GParam) (w00 : ℝ) :
    PlanGraph.Equivalent (Discount.interpret w00 (gold p))
      (Discount.interpret w00 (submitted p)) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x hx => ⟨x,(Discount.feasible (Discount.realize w00 d) x).mp hx,rfl,
      (Discount.cost w00 d x).symm⟩
  · exact fun d _ x hx => ⟨x,(Discount.feasible (Discount.realize w00 d) x).mpr hx,rfl,
      Discount.cost w00 d x⟩
end
#print axioms Discount.domain
#print axioms Discount.instant
#print axioms Discount.elapsed
#print axioms Discount.positive
#print axioms effective

#check effective

#check Discount.domain
#check Discount.instant
#check Discount.elapsed
#check Discount.positive
#check effective
