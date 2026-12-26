import Proof
-- status: threshold
-- scope: 输入编码仅保留可过参考固有运输方向和载重检查的目录项。已证所有动作的可用性与政策可行性、价值不变；完整最大化阈值等价，未断言未经编码的目录等价。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open PhysicalFreight
open scoped BigOperators
noncomputable section
open Freight Classical
attribute [local instance] Classical.propDecidable
variable {p : GParam}
def allowed (d : Input p) (t : Day p) (a : Move p) :=
    (∀ i j dest l, 0<a i j dest l → i ≠ dest ∧ i ≠ j ∧
      (j=(d.alt i dest).1 ∨ j=(d.alt i dest).2)) ∧
    ∀ i j, (∑ dest, ∑ l, a i j dest l) ≤ d.capacity t i j
def encoded (d : Input p) : Input p :=
  {d with catalog := fun t => (d.catalog t).filter (allowed d t)}
theorem sound (d : Input p) : Catalog (encoded d) := by
  intro t a h
  exact (Finset.mem_filter.mp h).2
theorem sameActions (d : Input p) (s : S p) (a : Move p) :
    actionOK (encoded d) s a ↔ actionOK d s a := by
  constructor
  · exact fun h => ⟨(Finset.mem_filter.mp h.1).1,h.2⟩
  · exact fun h => ⟨Finset.mem_filter.mpr ⟨h.1,h.2.1,h.2.2.1⟩,h.2⟩
theorem matchRows (d : Input p) (x : Policy p) :
    (submitted p).feasible (encoded d) (x.choose,x.worth) ↔
    (model p).feasible d x ∧ Best d x.worth := by
  rw [rows _ (sound d) x]
  change ((∀ s, actionOK (encoded d) s (x.choose s) ∧ x.worth s = Q d x.worth s (x.choose s)) ∧
    (∀ s a, actionOK (encoded d) s a → Q d x.worth s a ≤ x.worth s)) ↔ _
  simp only [sameActions]
  rfl
theorem R14 : ∀ p : GParam,(WholeReference.model p).sense=(submitted p).sense ∧
    ∀ d : Input p,(model p).accepts d → ∀ v : ℝ,
      (∃ x,(model p).feasible d x ∧ v ≤ (model p).value d x) ↔
      (∃ y,(submitted p).feasible (encoded d) y ∧ v ≤ (submitted p).value (encoded d) y) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd v
  constructor
  · rintro ⟨x,h,hv⟩
    obtain ⟨z,hz⟩ := solution d hd
    exact ⟨(z.choose,z.worth),(matchRows d z).mpr hz,hv.trans (dominates d hd z.worth hz.2 x h d.start)⟩
  · rintro ⟨⟨x,u⟩,h,hv⟩
    exact ⟨⟨x,u⟩,((matchRows d ⟨x,u⟩).mp h).1,hv⟩
#print axioms sameActions
#print axioms matchRows
end
#print axioms R14
#check R14

