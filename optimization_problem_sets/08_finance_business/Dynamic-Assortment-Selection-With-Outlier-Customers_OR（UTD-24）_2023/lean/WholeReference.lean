import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

structure Parameter where
  items : Nat
  horizon : Nat
  capacity : Nat
abbrev Item (p : Parameter) := Fin p.items
abbrev Offer (p : Parameter) := {s : Finset (Item p) // s.card ≤ p.capacity}
abbrev Choice (p : Parameter) := Option (Item p)
abbrev Obs (p : Parameter) := Offer p × Choice p
abbrev Law (p : Parameter) := Offer p → Choice p → ℝ
structure Hidden (p : Parameter) where
  outlier : Bool
  law : Law p
structure Past (p : Parameter) where
  customer : Hidden p
  observed : Obs p
structure Input (p : Parameter) where
  revenue : Item p → ℝ
  utility : Item p → ℝ
  contamination : ℝ
  knownBound : ℝ
  adversary : List (Past p) → Hidden p
abbrev Plan (p : Parameter) := List (Obs p) → Offer p → ℝ
abbrev Value (_ : Parameter) := ℝ
def compatible {p : Parameter} (s : Offer p) : Choice p → Prop
  | none => True | some i => i ∈ s.val
def typical {p : Parameter} (d : Input p) (s : Offer p) (i : Choice p) : ℝ :=
  (match i with | none => 1 | some j => if j ∈ s.val then d.utility j else 0)/(1+∑ j ∈ s.val, d.utility j)
def reward {p : Parameter} (d : Input p) (s : Offer p) :=
  (∑ j ∈ s.val, d.revenue j*d.utility j)/(1+∑ j ∈ s.val, d.utility j)
def lawOK {p : Parameter} (q : Law p) := ∀ s, (∑ i, q s i)=1 ∧ ∀ i, 0 ≤ q s i ∧ (¬ compatible s i → q s i=0)
def choiceProb {p : Parameter} (d : Input p) (c : Hidden p) (s : Offer p) (i : Choice p) :=
  if c.outlier then c.law s i else typical d s i
def validEnvironment {p : Parameter} (d : Input p) : Nat → List (Past p) → Nat → Prop
  | 0,_,n => (n:ℝ) ≤ d.contamination*p.horizon
  | k+1,h,n =>
    let c := d.adversary h
    lawOK c.law ∧ ∀ s i, compatible s i → 0 < choiceProb d c s i →
      validEnvironment d k (h++[⟨c,(s,i)⟩]) (n+(if c.outlier then 1 else 0))
def expectation {p : Parameter} (d : Input p) (a : Plan p) (best : ℝ) : Nat → List (Past p) → ℝ
  | 0,_ => 0
  | k+1,h => let c := d.adversary h
             ∑ s, a (h.map Past.observed) s*((best-reward d s) +
               ∑ i, choiceProb d c s i*expectation d a best k (h++[⟨c,(s,i)⟩]))
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.items ∧ 0 < p.horizon ∧ 0 ≤ d.contamination ∧ d.contamination < 1 ∧
    d.contamination ≤ d.knownBound ∧ (∀ i, 0 ≤ d.revenue i ∧ d.revenue i ≤ 1 ∧ 0 ≤ d.utility i ∧ d.utility i ≤ 1) ∧
    validEnvironment d p.horizon [] 0
  feasible := fun _ a => ∀ h, h.length < p.horizon → (∀ o ∈ h, compatible o.1 o.2) →
    (∑ s, a h s)=1 ∧ ∀ s, 0 ≤ a h s
  observe := fun _ a h s => if h.length < p.horizon ∧ (∀ o ∈ h, compatible o.1 o.2) then a h s else 0
  value := fun d a => expectation d a (sSup (Set.range (reward d))) p.horizon []
  sense := .min

end
end WholeReference
