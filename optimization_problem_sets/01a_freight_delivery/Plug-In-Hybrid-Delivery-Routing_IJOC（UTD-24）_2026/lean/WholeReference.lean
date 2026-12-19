import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! P0182. Fixed-speed routing subproblem; see mathematical_model.tex (59)–(63)
and the referenced flow/capacity constraints. Customers have positions 0..n-1;
n and n+1 are the distinct start and end depots. Padded non-arcs and waiting
at the return depot are fixed to zero. Each depot copy has its own location clock shared by all routes. -/
namespace WholeReference
open scoped BigOperators
set_option autoImplicit false

abbrev Parameter := Nat
abbrev Vertex (n : Parameter) := Fin (n + 2)
def customer {n : Nat} (i : Fin n) : Vertex n := ⟨i.val, by omega⟩
def start (n : Nat) : Vertex n := ⟨n, by omega⟩
def finish (n : Nat) : Vertex n := ⟨n + 1, by omega⟩

structure Input (n : Parameter) where
  arc : Vertex n → Vertex n → Bool
  demand : Fin n → ℝ
  capacity : ℝ
  fleet : Nat
  energy : Vertex n → Vertex n → ℝ
  distance : Vertex n → Vertex n → ℝ
  speed : Vertex n → Vertex n → ℝ
  allowance : Vertex n → Vertex n → ℝ
  earliest : Vertex n → ℝ
  latest : Vertex n → ℝ

def legal {n : Nat} (d : Input n) : Prop :=
  0 < d.capacity ∧ 1 ≤ d.fleet ∧ (∀ i, 0 < d.demand i) ∧
  (∀ v, d.earliest v ≤ d.latest v) ∧
  ∀ u v, d.arc u v = true →
    u ≠ v ∧ u ≠ finish n ∧ v ≠ start n ∧ 0 < d.distance u v ∧ 0 < d.speed u v

structure Plan (n : Parameter) where
  take : Vertex n → Vertex n → Bool
  time : Vertex n → ℝ
  wait : Vertex n → ℝ

abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0

noncomputable def feasible {n : Nat} (d : Input n) (x : Plan n) : Prop := by
  classical
  let outCount := fun u => ∑ v, bit (x.take u v)
  let inCount := fun v => ∑ u, bit (x.take u v)
  -- For an integer number of vehicles m and positive Q, ceil(q/Q) ≤ m iff q ≤ Q*m.
  exact (∀ u v, x.take u v = true → d.arc u v = true) ∧
    (∑ i, d.demand i) ≤ d.capacity * outCount (start n) ∧
    outCount (start n) ≤ (d.fleet : ℝ) ∧
    (∀ i : Fin n, outCount (customer i) = 1 ∧ outCount (customer i) = inCount (customer i)) ∧
    (∀ s : Finset (Fin n), s.Nonempty →
      (∑ i ∈ s, d.demand i) ≤ d.capacity *
        (∑ i ∈ s, ∑ v : Vertex n, if v ∈ s.image customer then 0 else bit (x.take (customer i) v))) ∧
    (∀ v, d.earliest v ≤ x.time v ∧ x.time v ≤ d.latest v ∧ 0 ≤ x.wait v) ∧
    x.wait (finish n) = 0 ∧
    ∀ u v, d.arc u v = true →
      x.time u + x.wait u + d.distance u v / d.speed u v - x.time v ≤
        (1 - bit (x.take u v)) * d.allowance u v

noncomputable def model (n : Parameter) : ModelJudge.Model (Input n) (Plan n) (Value n) where
  Raw := fun _ => Plan n
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ u, ∑ v, d.energy u v * bit (x.take u v)
  sense := .min

end WholeReference
