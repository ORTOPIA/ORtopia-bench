import Diffusion
import Mathlib.Data.Real.EReal
namespace Queue
open scoped BigOperators
noncomputable section
abbrev Class (m : Nat) := Fin m
abbrev State (m : Nat) := Class m → Nat
abbrev Policy (m : Nat) := State m → State m
structure Data (m : Nat) where
  servers : Nat
  start : State m
  lambda : Class m → ℝ
  mu : Class m → ℝ
  abandon : Class m → ℝ
  penalty : Class m → ℝ
  holding : Class m → ℝ
  discount : ℝ
  theta : ℝ
  sequenceMode : Bool
variable {m : Nat}
def action (N : Nat) (q a : State m) :=
  (∀ i, a i ≤ q i) ∧ (∑ i, a i) = min N (∑ i, q i)
def load (d : Data m) (i : Class m) := d.lambda i / d.mu i
def share (d : Data m) (i : Class m) := load d i / ∑ j, load d j
def arrival (d : Data m) (i : Class m) :=
  if d.sequenceMode then ((d.servers : ℝ) - d.theta * Real.sqrt d.servers) * share d i * d.mu i
  else d.lambda i
def departure (d : Data m) (q a : State m) (i : Class m) :=
  d.mu i * a i + d.abandon i * ((q i : ℝ) - a i)
def rate (d : Data m) (q a : State m) := ∑ i, (arrival d i + departure d q a i)
def waiting (d : Data m) (q a : State m) :=
  ∑ i, (d.holding i + d.abandon i * d.penalty i) * ((q i : ℝ) - a i)
def up (q : State m) (i : Class m) : State m := Function.update q i (q i+1)
def down (q : State m) (i : Class m) : State m := Function.update q i (q i-1)
def generator (d : Data m) (q a : State m) (V : State m → ℝ) :=
  ∑ i, (arrival d i * (V (up q i)-V q) +
    if 0 < q i then departure d q a i * (V (down q i)-V q) else 0)
def accepts (d : Data m) := 0 < m ∧ 0 < d.servers ∧ 0 < d.discount ∧
  (d.sequenceMode = true → d.theta < Real.sqrt d.servers) ∧
  ∀ i, 0 < d.lambda i ∧ 0 < d.mu i ∧ 0 < d.penalty i ∧ 0 ≤ d.holding i ∧
    0 ≤ d.abandon i ∧ 0 < d.holding i + d.abandon i*d.penalty i

-- Discounted residence cost up to the n-th jump. The exponential holding
-- time contributes 1/(discount+rate); the remaining terms are jump rates.
def stopped (d : Data m) (π : Policy m) : Nat → State m → ℝ
  | 0, _ => 0
  | n+1, q =>
    let a := π q
    (waiting d q a + ∑ i, (arrival d i * stopped d π n (up q i) +
      if 0 < q i then departure d q a i * stopped d π n (down q i) else 0)) /
      (d.discount + rate d q a)
def finite (m : Nat) : ModelJudge.Model (Data m) (Policy m) ENNReal where
  Raw := fun _ => Policy m
  accepts := accepts
  feasible := fun d π => ∀ q, action d.servers q (π q)
  observe := fun _ π => π
  value := fun d π => ⨆ n : Nat, ENNReal.ofReal (stopped d π n d.start)
  sense := .min
end
end Queue

namespace WholeReference
abbrev Parameter := Diffusion.Parameter
abbrev Input (p : Parameter) := Sum (Diffusion.Input p) (Queue.Data p.nClass)
abbrev Plan (p : Parameter) := Sum (Diffusion.Plan p) (Queue.Policy p.nClass)
abbrev Value (p : Parameter) := Sum p.Cost ENNReal
def combine (p : Parameter)
    (a : ModelJudge.Model (Diffusion.Input p) (Diffusion.Plan p) p.Cost)
    (b : ModelJudge.Model (Queue.Data p.nClass) (Queue.Policy p.nClass) ENNReal) :
    ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun d => match d with | .inl u => a.Raw u | .inr u => b.Raw u
  accepts := Sum.elim a.accepts b.accepts
  feasible := fun d => match d with | .inl u => a.feasible u | .inr u => b.feasible u
  observe := fun d => match d with
    | .inl u => fun x => .inl (a.observe u x)
    | .inr u => fun x => .inr (b.observe u x)
  value := fun d => match d with
    | .inl u => fun x => .inl (a.value u x)
    | .inr u => fun x => .inr (b.value u x)
  sense := .min
noncomputable def model (p : Parameter) := combine p (Diffusion.model p) (Queue.finite p.nClass)
end WholeReference
