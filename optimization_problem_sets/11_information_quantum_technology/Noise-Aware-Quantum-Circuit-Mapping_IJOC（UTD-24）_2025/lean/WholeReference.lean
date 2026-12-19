import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  logical : Nat
  physical : Nat
  transitions : Nat
  adjacent : Fin physical → Fin physical → Bool
  gateAt : Fin (transitions + 1) → Fin logical → Fin logical → Bool
abbrev Q (p : Parameter) := Fin p.logical
abbrev V (p : Parameter) := Fin p.physical
abbrev T (p : Parameter) := Fin (p.transitions + 1)
abbrev Edge (p : Parameter) := {e : V p × V p // p.adjacent e.1 e.2 = true}
abbrev Gate (p : Parameter) (t : T p) := {g : Q p × Q p // p.gateAt t g.1 g.2 = true}
abbrev Spectator {p : Parameter} (e : Edge p) := {v : V p //
  (p.adjacent e.val.1 v = true ∧ v ≠ e.val.2) ∨ (p.adjacent e.val.2 v = true ∧ v ≠ e.val.1)}
structure Input (p : Parameter) where
  distance : V p → V p → Nat
  weight : ℝ
  singleNoise : V p → ℝ
  gateNoise : Edge p → ℝ
  measuredRatio : (e : Edge p) → Spectator e → ℝ
structure Plan (p : Parameter) where
  placed : T p → Q p → V p → Bool
  moved : Fin p.transitions → Q p → V p → V p → Bool
  execute : (t : T p) → Gate p t → Edge p → Bool
  exposed : (t : T p) → Gate p t → (e : Edge p) → Spectator e → Q p → Bool
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def walk (p : Parameter) : Nat → V p → V p → Prop
  | 0, i, j => i = j
  | n+1, i, j => ∃ k, p.adjacent i k = true ∧ walk p n k j

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => p.logical ≤ p.physical ∧ (∀ i j, p.adjacent i j = p.adjacent j i) ∧
    (∀ i j, walk p (d.distance i j) i j ∧ ∀ n, walk p n i j → d.distance i j ≤ n) ∧
    (∀ t (g : Gate p t), g.val.1 ≠ g.val.2) ∧
    (∀ t (a b : Gate p t), a ≠ b → a.val.1 ≠ b.val.1 ∧ a.val.1 ≠ b.val.2 ∧
      a.val.2 ≠ b.val.1 ∧ a.val.2 ≠ b.val.2) ∧
    0 ≤ d.weight ∧ d.weight ≤ 1 ∧ (∀ i, 0 ≤ d.singleNoise i) ∧
    (∀ e, 0 ≤ d.gateNoise e ∧ ∀ v, 0 ≤ d.measuredRatio e v)
  feasible := fun _ x =>
    (∀ t q i, bit (x.placed t.castSucc q i) = (∑ j, bit (x.moved t q i j)) ∧
      bit (x.placed t.succ q i) = ∑ j, bit (x.moved t q j i)) ∧
    (∀ t q, (∑ i, bit (x.placed t q i)) = 1) ∧ (∀ t i, (∑ q, bit (x.placed t q i)) ≤ 1) ∧
    (∀ t g, (∑ e, bit (x.execute t g e)) = 1) ∧
    (∀ t i, (∑ q, bit (x.placed t q i)) = ∑ q, bit (x.placed 0 q i)) ∧
    (∀ t (g : Gate p t) i,
      (∑ e : Edge p, if e.val.1 = i then bit (x.execute t g e) else 0) = bit (x.placed t g.val.1 i) ∧
      (∑ e : Edge p, if e.val.2 = i then bit (x.execute t g e) else 0) = bit (x.placed t g.val.2 i)) ∧
    (∀ t g e v q, bit (x.exposed t g e v q) ≤ bit (x.placed t q v.val) ∧
      bit (x.exposed t g e v q) ≤ bit (x.execute t g e) ∧
      bit (x.placed t q v.val) + bit (x.execute t g e) - 1 ≤ bit (x.exposed t g e v q))
  observe := fun _ x => x
  value := fun d x =>
    let movement := ∑ t, ∑ q, ∑ i, ∑ j, (d.distance i j : ℝ) * bit (x.moved t q i j)
    let single := ∑ t, ∑ q, ∑ i, d.singleNoise i * bit (x.placed t q i)
    let gates := ∑ t, ∑ g, ∑ e, d.gateNoise e * bit (x.execute t g e)
    let cross := ∑ t, ∑ g, ∑ e : Edge p, ∑ v : Spectator e, ∑ q,
      max 0 ((d.measuredRatio e v - 1) * d.singleNoise v.val) * bit (x.exposed t g e v q)
    (1 - d.weight) * movement + d.weight * (single + gates + cross)
  sense := .min
end
end WholeReference
