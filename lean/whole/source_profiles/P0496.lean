namespace Pooling
open WholeReference MeasureTheory
noncomputable section
-- Asking for one symmetric equilibrium does not quantify over every possible policy.
def certificate (a : ℝ) (x : Strategies) (v : Firm → Short → ℝ) : Prop :=
  (model ()).feasible a x ∧
  (∀ i c, x.first i c = Measure.dirac a) ∧
  (∀ i p q w, x.second i p q w = x.second (!i) p q (w.map Bool.not)) ∧
  (model ()).value a x = v

def announced (a : ℝ) : Firm → Short → ℝ := fun _ s => if s then a else 3/2*a

theorem certify (a : ℝ) (ha : 0 < a) (hb : a < 1) :
    certificate a (profile a) (announced a) := by
  obtain ⟨f,h,g,k⟩ := solved a ha hb
  refine ⟨f,h,g,?_⟩
  funext i s
  cases s
  · exact (k i).2
  · exact (k i).1

theorem submittedValue (a : ℝ) (ha : 0 < a) (hb : a < 1) (v : Firm → Short → ℝ) :
    certificate a (profile a) v ↔ v = announced a := by
  constructor
  · intro h
    exact h.2.2.2.symm.trans (certify a ha hb).2.2.2
  · rintro rfl
    exact certify a ha hb
end
end Pooling
#print axioms Pooling.certify
#print axioms Pooling.submittedValue
