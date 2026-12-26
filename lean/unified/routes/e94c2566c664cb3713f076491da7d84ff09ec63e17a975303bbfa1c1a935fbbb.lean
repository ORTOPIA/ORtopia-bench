import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
open Metro
def chronological (d : GInput p) := ∀ l (a b : Visit l), a.val + 1 = b.val →
  (d.offset l a : ℝ) < (d.offset l b : ℝ) - (d.dwell l b : ℝ)
def reference (p : GParam) := {model p with
  accepts := fun d => (model p).accepts d ∧ Nonempty (Line p) ∧ chronological d}
lemma order_iff (d : GInput p) : chronological d ↔ orderOK d := by
  constructor
  · intro h l a b hab
    have e := lt_sub_iff_add_lt.mp (h l a b hab)
    exact_mod_cast e
  · intro h l a b hab
    apply lt_sub_iff_add_lt.mpr
    exact_mod_cast h l a b hab
theorem result (p : GParam) : PlanGraph.Equivalent (reference p) (submitted p) := by
  refine ⟨rfl,?_⟩
  intro d hd
  obtain ⟨i⟩ := hd.2.1
  have pos : 0 < p.lines := Nat.zero_lt_of_lt i.isLt
  exact (Metro.fullClaim p).2 d ⟨hd.1,(order_iff d).mp hd.2.2,pos⟩
end R15
end
#check R15.result
#print axioms R15.result
