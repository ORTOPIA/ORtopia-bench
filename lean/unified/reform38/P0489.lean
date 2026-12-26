set_option autoImplicit false
noncomputable section
namespace Reform38
open WholeReference MeasureTheory
open scoped ENNReal

-- One common event of full measure covers all times, including along the
-- recovered optimal controller. Infinite costs are allowed.
def minimum {I P : Type} (m : ModelJudge.Model I P ℝ≥0∞) (d : I) (x : m.Raw d) : Prop :=
  m.feasible d x ∧ ∀ y, m.feasible d y → m.value d x ≤ m.value d y

theorem valid : ∀ p : WholeReference.Parameter,
    (WholeReference.model p).sense = .min ∧ (_root_.submitted p).sense = .min ∧
    ∀ d, (WholeReference.model p).accepts d →
      (∀ x, (WholeReference.model p).feasible d x →
        ∃ y, (_root_.submitted p).feasible d y ∧
          (∀ᵐ w ∂d.paths, ∀ n,
            stock d ((_root_.submitted p).observe d y) w n =
              stock d ((WholeReference.model p).observe d x) w n ∧
            act ((_root_.submitted p).observe d y) w n =
              act ((WholeReference.model p).observe d x) w n) ∧
          (_root_.submitted p).value d y = (WholeReference.model p).value d x ∧
          (minimum (WholeReference.model p) d x → minimum (_root_.submitted p) d y)) ∧
      (∀ y, (_root_.submitted p).feasible d y →
        (WholeReference.model p).feasible d ((_root_.submitted p).observe d y) ∧
        (WholeReference.model p).value d ((_root_.submitted p).observe d y) =
          (_root_.submitted p).value d y ∧
        (minimum (_root_.submitted p) d y →
          minimum (WholeReference.model p) d ((_root_.submitted p).observe d y))) ∧
      (∀ b : ℝ≥0∞, (∃ x, (WholeReference.model p).feasible d x ∧
                          (WholeReference.model p).value d x = b) ↔
        ∃ y, (_root_.submitted p).feasible d y ∧ (_root_.submitted p).value d y = b) := by
  intro p
  refine ⟨rfl,rfl,?_⟩
  intro d hd
  obtain ⟨go,back,values⟩ := (threshold31 p).2 d hd
  refine ⟨?_,?_,values⟩
  · intro x hx
    obtain ⟨y,hy,state,cost⟩ := go x hx
    refine ⟨y,hy,state,cost,fun opt => ⟨hy,?_⟩⟩
    intro z hz
    obtain ⟨h,e⟩ := back z hz
    exact cost.trans_le ((opt.2 _ h).trans_eq e)
  · intro y hy
    obtain ⟨h,cost⟩ := back y hy
    refine ⟨h,cost,fun opt => ⟨h,?_⟩⟩
    intro x hx
    obtain ⟨z,hz,_,e⟩ := go x hx
    exact cost.trans_le ((opt.2 z hz).trans_eq e)

end Reform38
end
#print axioms Reform38.valid
