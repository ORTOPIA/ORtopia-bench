import Witness
set_option autoImplicit false
namespace Business0446
theorem rawMismatch :
    ¬ ∀ p : GParam, PlanGraph.Strict.AllFeasible (WholeReference.model p) (submitted p) :=
  fun pairs => Strict34.separate (fun p => PlanGraph.Strict.allFeasible_iff.mp (pairs p))
end Business0446
#print axioms Business0446.rawMismatch

-- BUSINESS EXTENSION
noncomputable section
namespace Business0446
open AdaptedBookingScopes Booking MeasureTheory
variable {p : GParam}
-- All possible request histories, even those assigned probability zero.
def physical (d : Input p) (x : Rule p) : Prop :=
  (WholeReference.model p).feasible d x ∧ ∀ w, Valid w → Fit d x w
def actions (x y : Rule p) : Prop := ∀ w, Valid w → ∀ t, x.accept t w = y.accept t w

theorem allPairs (d : Input p) (hd : (WholeReference.model p).accepts d) :
    (WholeReference.model p).sense = (submitted p).sense ∧
    (∀ x, physical d x → ∃ y, (submitted p).feasible d y ∧ actions x y ∧
      (WholeReference.model p).value d x = (submitted p).value d y) ∧
    (∀ y, (submitted p).feasible d y → ∃ x, physical d x ∧ actions x y ∧
      (WholeReference.model p).value d x = (submitted p).value d y) := by
  have h := previous p d hd
  refine ⟨rfl,?_,?_⟩
  · intro x hx
    obtain ⟨a,b⟩ := forward d h x hx.1
    refine ⟨clip d x,a,?_,val d x _ b⟩
    intro w hw t
    exact (if_pos (show fitsNow d x t w from fun i => (hx.2 w hw i).2 t)).symm
  · intro x hx
    have eq (w : Path p) (hw : Valid w) (t : T p) : (clean x).accept t w = x.accept t w := by
      change gate x t (Mask t w) = _
      rw [gate,if_pos (mask_valid t w hw)]
      apply (hx.1 t).1
      refine ⟨mask_valid t w hw,hw,?_⟩
      intro k j hk
      exact if_pos ⟨hk,k.isLt⟩
    obtain ⟨a,b⟩ := backwards d h x hx
    refine ⟨clean x,⟨a,?_⟩,eq,val d _ x b⟩
    intro w hw i
    obtain ⟨_,f,g⟩ := hx
    constructor
    · have u := g w i hw
      simp only [selection] at u
      simpa only [eq w hw] using u
    · intro t
      have u := f w t i hw
      simp only [selection] at u
      simpa only [eq w hw] using u
end Business0446
end
#print axioms Business0446.allPairs
