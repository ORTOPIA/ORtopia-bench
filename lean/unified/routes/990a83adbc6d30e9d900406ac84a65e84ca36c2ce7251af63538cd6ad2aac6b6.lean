import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
open Rail
-- Sorted breakpoints reduce the domain check to the first runtime level.
def reference (p : GParam) := {model p with
  accepts := fun d => (model p).accepts d ∧ ∀ s (a : Fin (p.levels s)), a.val=0 → 0 ≤ d.lower s a}
lemma nonneg (d : GInput p) (hd : (reference p).accepts d) : phys d := by
  intro s a
  let i : Fin (p.levels s) := ⟨0,(hd.1.2 s).1⟩
  exact (hd.2 s i rfl).trans ((hd.1.2 s).2.1.monotone (show i ≤ a from Nat.zero_le _))
theorem result (p : GParam) : PlanGraph.Equivalent (reference p) (submitted p) ∧
    ∀ d : GInput p, (reference p).accepts d → ∀ y : Y p, (submitted p).feasible d y →
      ∃ x : State p, (model p).feasible d x ∧ y = pack d x (taken d x) ∧
        (submitted p).value d y = (model p).value d x := by
  refine ⟨⟨rfl,fun d hd => (Rail.fullClaim p).2 d ⟨hd.1,nonneg d hd⟩⟩,?_⟩
  intro d hd y hy
  obtain ⟨x,w,rfl,b,g⟩ := decomp d y hy
  obtain ⟨f,rfl⟩ := (packed d x w b g (nonneg d hd)).mp hy
  exact ⟨x,f,rfl,Rail.cost d x⟩
end R15
end
#check R15.result
#print axioms R15.result
