import Repair

/- The candidate may use any private variables and any observation map. The
   only obligations used here are that a feasible plan can be transferred
   at a cost no higher in each direction, on the same reference input.
   A strict gap between an attained value and a bound on *all* opponents
   also excludes equality of infima when an optimum is unattained. -/
set_option autoImplicit false
noncomputable section
namespace Separation37
open ModelJudge

variable {I P : Type}
def strictGap (a b : Model I P ℝ) (d : I) : Prop :=
  ∃ x : a.Raw d, a.feasible d x ∧ ∃ upper lower : ℝ,
    a.value d x ≤ upper ∧ upper < lower ∧ ∀ y, b.feasible d y → lower ≤ b.value d y

def transfer (a b : Model I P ℝ) (d : I) : Prop :=
  ∀ x, a.feasible d x → ∃ y, b.feasible d y ∧ b.value d y ≤ a.value d x

def compatible (a b : Model I P ℝ) : Prop :=
  a.sense = b.sense ∧ ∀ d, a.accepts d → transfer a b d ∧ transfer b a d

def separates (a b : Model I P ℝ) : Prop :=
  a.sense = .min ∧ b.sense = .min ∧
  ∃ d, a.accepts d ∧ (strictGap a b d ∨ strictGap b a d)

theorem impossible {a b : Model I P ℝ} {d : I}
    (h : strictGap a b d) : ¬ transfer a b d := by
  rintro tr
  obtain ⟨x,hx,u,l,hu,lt,lower⟩ := h
  obtain ⟨y,hy,hv⟩ := tr x hx
  exact lt.not_le ((lower y hy).trans (hv.trans hu))

theorem emptySide {a b : Model I P ℝ} {d : I}
    (hx : ∃ x, a.feasible d x) (none : ¬ ∃ y, b.feasible d y) : strictGap a b d := by
  obtain ⟨x,h⟩ := hx
  exact ⟨x,h,_,a.value d x + 1,le_rfl,lt_add_one _,fun y hy => (none ⟨y,hy⟩).elim⟩

theorem negative {a b : Model I P ℝ} (h : separates a b) : ¬ compatible a b := by
  rintro c
  obtain ⟨_,_,d,hd,left|right⟩ := h
  · exact impossible left (c.2 d hd).1
  · exact impossible right (c.2 d hd).2

-- Same objective sense is checked separately. There is no constraint on
-- the number, names, or types of the participant's auxiliary variables.
theorem fullGraph {a b : Model I P ℝ} (h : PlanGraph.Equivalent a b) : compatible a b := by
  refine ⟨h.1, ?_⟩
  intro d hd
  constructor
  · intro x hx
    obtain ⟨y,hy,_,v⟩ := (h.2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
    exact ⟨y,hy,le_of_eq v⟩
  · intro y hy
    obtain ⟨x,hx,_,v⟩ := (h.2 d hd _ _).mpr ⟨y,hy,rfl,rfl⟩
    exact ⟨x,hx,le_of_eq v⟩

theorem identitySafe (a : Model I P ℝ) : ¬ separates a a := by
  have t : ∀ d, transfer a a d := fun _ x hx => ⟨x,hx,le_rfl⟩
  exact fun h => negative h ⟨rfl,fun d _ => ⟨t d,t d⟩⟩

end Separation37
end
#print axioms Separation37.impossible
#print axioms Separation37.emptySide
#print axioms Separation37.negative
#print axioms Separation37.fullGraph
#print axioms Separation37.identitySafe
