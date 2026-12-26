import Check17
import Mathlib.Tactic.Linarith
open WholeReference PlanGraph
open private WholeReference.startSlot WholeReference.finish from WholeReference
set_option autoImplicit false
namespace Original94
-- slotData, with the same start and WholeReference.finish fields as the submitted calendar.
theorem result {p : GParam} (d : GInput p)
    (hl : 0 < d.slotLength) (ht : 0 ≤ d.horizon) (hu : 0 ≤ d.unloadTime)
    (hc : ∀ i, 0 < d.demand i ∧ 0 ≤ d.service i ∧ d.earliest i ≤ d.latest i)
    (hd : ∀ i j, 0 ≤ d.driveTime i j ∧ 0 ≤ d.distance i j)
    (hs : Audit94.rawCalendar d) :
    (model p).accepts d ∧
    (∀ u : U p, 0 < WholeReference.finish d u - WholeReference.startSlot d u ∧ WholeReference.finish d u - WholeReference.startSlot d u ≤ d.slotLength) ∧
    ∀ plan v, Reachable (model p) d plan v ↔ Reachable (submitted p) d plan v := by
  have slots (u : U p) : WholeReference.startSlot d u < WholeReference.finish d u ∧
      WholeReference.finish d u ≤ d.horizon ∧ WholeReference.finish d u - WholeReference.startSlot d u ≤ d.slotLength := by
    unfold WholeReference.finish WholeReference.startSlot
    rcases hs with ⟨l,r⟩
    split
    · next h =>
      rw [← h,Nat.cast_add,Nat.cast_one] at l r
      exact ⟨by linarith,le_rfl,by linarith⟩
    · next h =>
      have n : u.val+1 < p.slots := lt_of_le_of_ne u.isLt h
      have m : ((u.val : ℝ)+1)+1 ≤ (p.slots : ℝ) := by
        have h2 : u.val+1+1 ≤ p.slots := n
        exact_mod_cast h2
      have q := mul_le_mul_of_nonneg_right m hl.le
      exact ⟨by linarith,by linarith,by linarith⟩
  have accepted : (model p).accepts d :=
    ⟨hl,ht,hu,hc,hd,fun u => ⟨(slots u).1.le,(slots u).2.1⟩⟩
  exact ⟨accepted,fun u => ⟨sub_pos.mpr (slots u).1,(slots u).2.2⟩,(R13exact p).2 d accepted⟩
end Original94
#check Original94.result
#print axioms Original94.result
