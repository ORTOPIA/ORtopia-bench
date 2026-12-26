import Proof
set_option autoImplicit false
noncomputable section
open WholeReference PlanGraph Classical
attribute [local instance] Classical.propDecidable
namespace Exact520
open scoped BigOperators
variable {p : Parameter}
abbrev N (q : Parameter) := Fin q.nNode
abbrev F (q : Parameter) := Fin q.nFacility
abbrev C (q : Parameter) := Fin q.nColumn
abbrev Req (q : Parameter) := N q → F q → ℝ

structure Activity (p : Parameter) where
  dimension : N p → Nat
  rows : N p → Nat
  allowed : ∀ n, (Fin (dimension n) → ℝ) → Prop
  usage : ∀ n, Fin (rows n) → Fin (dimension n) → ℝ
  base : ∀ n, Fin (rows n) → ℝ
  grow : ∀ n, Fin (rows n) → N p → F p → ℝ
  rate : ∀ n, Fin (dimension n) → ℝ

abbrev V (a : Activity p) (n : N p) := Fin (a.dimension n) → ℝ
def cost (a : Activity p) (n : N p) (z : V a n) := ∑ i, a.rate n i * z i
def can (d : Input p) (a : Activity p) (n : N p) (b : Req p) (z : V a n) :=
  a.allowed n z ∧ ∀ r, (∑ i, a.usage n r i * z i) ≤
    a.base n r + ∑ h, if d.ancestor h n then ∑ f, a.grow n r h f * b h f else 0
def matchingColumn (d : Input p) (n : N p) (b : Req p) (j : C p) :=
  d.available n j ∧ ∀ h, d.ancestor h n → ∀ f, d.request n j h f = b h f
def complete (d : Input p) (a : Activity p) :=
  ∀ (n : N p) (b : Req p), (∀ h, d.ancestor h n → ∀ f, b h f = 0 ∨ b h f = 1) →
    (∃ z, can d a n b z) → ∃! j, matchingColumn d n b j
def columns (d : Input p) (a : Activity p) :=
  ∀ n j, d.available n j → ∃ z, can d a n (d.request n j) z ∧
    d.operatingCost n j = cost a n z ∧
    ∀ y, can d a n (d.request n j) y → cost a n z ≤ cost a n y

/-- Original input tests coverage/column as opposed to assuming that the
    recorded number is an optimum. This includes zero-probability nodes. -/
theorem result (d : Input p) (a : Activity p) (hd : (model p).accepts d)
    (hc : complete d a) (hy : columns d a) :
    (∀ (n : N p) (b : Req p), (∀ h, d.ancestor h n → ∀ f, b h f = 0 ∨ b h f = 1) →
      (∃ z, can d a n b z) → ∃! j, matchingColumn d n b j) ∧
    (∀ n j, d.available n j → IsLeast
       {v : ℝ | ∃ z, can d a n (d.request n j) z ∧ cost a n z = v}
       (d.operatingCost n j)) ∧
    ∀ x v, Reachable (model p) d x v ↔ Reachable (submitted p) d x v := by
  refine ⟨hc, ?_, (R13exact p).2 d hd⟩
  intro n j hj
  obtain ⟨z,hz,e,h⟩ := hy n j hj
  refine ⟨⟨z,hz,e.symm⟩, ?_⟩
  rintro _ ⟨y,fy,rfl⟩
  rw [e]
  exact h y fy
end Exact520
#check Exact520.result
#print axioms Exact520.result
