noncomputable section
open MeasureTheory
namespace Reform38

-- Compare the actions actually taken at every time on one common
-- full-measure set. Both recovered rules satisfy the respective original
-- feasibility predicates, including their information restrictions.
theorem valid : ∀ p : WholeReference.Parameter,
    (WholeReference.model p).sense = (_root_.submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d →
      (∀ x, (WholeReference.model p).feasible d x →
        (_root_.submitted p).feasible d (Booking.clip d x) ∧
        (∀ᵐ w ∂d.law, ∀ t,
          ((WholeReference.model p).observe d x).accept t w =
          ((_root_.submitted p).observe d (Booking.clip d x)).accept t w) ∧
        (WholeReference.model p).value d x =
          (_root_.submitted p).value d (Booking.clip d x)) ∧
      (∀ y, (_root_.submitted p).feasible d y →
        (WholeReference.model p).feasible d (Booking.clean y) ∧
        (∀ᵐ w ∂d.law, ∀ t,
          ((WholeReference.model p).observe d (Booking.clean y)).accept t w =
          ((_root_.submitted p).observe d y).accept t w) ∧
        (WholeReference.model p).value d (Booking.clean y) =
          (_root_.submitted p).value d y) ∧
      (∀ v, (∃ x, (WholeReference.model p).feasible d x ∧
                   (WholeReference.model p).value d x = v) ↔
             ∃ y, (_root_.submitted p).feasible d y ∧ (_root_.submitted p).value d y = v) := by
  intro p
  refine ⟨(ortopiaTransfer p).1, ?_⟩
  intro d hd
  have ha := previous p d hd
  refine ⟨?_, ?_, (R14.sameValues p).2 d hd⟩
  · intro x hx
    obtain ⟨hy, same⟩ := Booking.forward d ha x hx
    exact ⟨hy, same, Booking.val d x _ same⟩
  · intro y hy
    obtain ⟨hx, same⟩ := Booking.backwards d ha y hy
    exact ⟨hx, same, Booking.val d _ y same⟩

end Reform38
end
#print axioms Reform38.valid
