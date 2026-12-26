import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
def dataOK (d : GInput p) : Prop :=
  (model p).accepts d ∧
  (∀ v, 0 ≤ d.minBattery v ∧ 0 ≤ d.onboardPower v) ∧
  (∀ i, d.chargeable i = false → d.nodePower i = 0)
def reference (p : GParam) := {model p with accepts := dataOK}
lemma compatible (d : GInput p) (h : dataOK d) : physical d := by
  refine fun v => ⟨(h.2.1 v).1,fun i hi => ?_⟩
  rw [h.2.2 i hi,min_eq_right (h.2.1 v).2]
theorem result (p : GParam) :
    PlanGraph.Equivalent (reference p) (submitted p) ∧
    ∀ d : GInput p, dataOK d → ∀ x : GPlan p,
      (model p).feasible d x ↔ (submitted p).feasible d x := by
  refine ⟨⟨rfl,fun d hd => (fullClaim p).2 d ⟨hd.1,compatible d hd⟩⟩,?_⟩
  intro d hd x
  exact ⟨fun h => (same d hd.1 (compatible d hd) x (fromGold d x h)).mp h,
    fun h => (same d hd.1 (compatible d hd) x (fromSub d x h)).mpr h⟩
end R15
end
#check R15.result
#print axioms R15.result
