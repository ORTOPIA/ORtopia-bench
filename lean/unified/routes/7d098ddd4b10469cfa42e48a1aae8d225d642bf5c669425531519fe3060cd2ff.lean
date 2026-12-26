import Proof
open WholeReference PlanGraph
set_option autoImplicit false
namespace Original75
-- No constraint on the actual makespan is introduced by validM.
theorem result {p : GParam} (d : GInput p) :
    (∀ plan v, Reachable (gold p) d plan v ↔ Reachable (submitted p) d plan v) ∧
    ((0 ≤ d.horizon ∧ d.horizon ≤ d.bigM) ↔
     (0 ≤ d.horizon ∧ ∀ s f : ℝ, 0 ≤ s → s ≤ d.horizon → 0 ≤ f → f ≤ d.horizon → f-s ≤ d.bigM)) := by
  constructor
  · intro plan v
    constructor
    · rintro ⟨x,hx,rfl,rfl⟩
      exact ⟨_, Machine.forward x hx, Machine.original x hx, rfl⟩
    · rintro ⟨x,hx,rfl,rfl⟩
      exact ⟨_, Machine.reverse x hx,rfl,rfl⟩
  · constructor
    · rintro ⟨a,b⟩
      exact ⟨a,fun _ _ hs _ _ hf => le_trans (sub_le_self _ hs) (le_trans hf b)⟩
    · rintro ⟨a,b⟩
      exact ⟨a,by simpa using b 0 d.horizon le_rfl a a le_rfl⟩
end Original75
#check Original75.result
#print axioms Original75.result
