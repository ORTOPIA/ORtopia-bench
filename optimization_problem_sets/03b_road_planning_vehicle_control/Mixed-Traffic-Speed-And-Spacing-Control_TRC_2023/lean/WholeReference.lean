import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  subsystems : Nat
  past : Nat
  forecast : Nat
  followers : Fin subsystems → Nat
  samples : Fin subsystems → Nat
abbrev I (p : Parameter) := Fin p.subsystems
abbrev Y (p : Parameter) (i : I p) := Fin (p.followers i + 2)
abbrev F (p : Parameter) := Fin p.forecast
abbrev H (p : Parameter) := Fin p.past
abbrev Col (p : Parameter) (i : I p) := Fin ((p.samples i - (p.past+p.forecast))+1)
structure Input (p : Parameter) where
  recordedControl : (i : I p) → Fin (p.samples i) → ℝ
  recordedReference : (i : I p) → Fin (p.samples i) → ℝ
  recordedOutput : (i : I p) → Fin (p.samples i) → Y p i → ℝ
  pastControl : I p → H p → ℝ
  pastReference : I p → H p → ℝ
  pastOutput : (i : I p) → H p → Y p i → ℝ
  equilibriumSpacing : ℝ
  spacingLow : ℝ
  spacingHigh : ℝ
  accelLow : ℝ
  accelHigh : ℝ
  speedWeight : ℝ
  spaceWeight : ℝ
  accelWeight : ℝ
  coefficientWeight : I p → ℝ
  mismatchWeight : I p → ℝ
structure Plan (p : Parameter) where
  coefficient : (i : I p) → Col p i → ℝ
  copied : (i : I p) → Col p i → ℝ
  spacingError : I p → F p → ℝ
  acceleration : I p → F p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def sample {n : Nat} (a : Fin n → ℝ) (j : Nat) : ℝ :=
  if h : j < n then a ⟨j,h⟩ else 0
private def hankel {p : Parameter} {i : I p} (a : Fin (p.samples i) → ℝ)
    (g : Col p i → ℝ) (row : Nat) := ∑ c : Col p i, sample a (row+c.val)*g c
private def exciting {n : Nat} (a : Fin n → ℝ) (order : Nat) : Prop :=
  ∀ z : Fin order → ℝ, (∀ c : Fin ((n-order)+1),
    (∑ r : Fin order, z r*sample a (r.val+c.val)) = 0) → ∀ r, z r = 0
private def lastSpeed {p : Parameter} (i : I p) : Y p i := ⟨p.followers i, by omega⟩
private def spacing {p : Parameter} (i : I p) : Y p i := Fin.last (p.followers i+1)
private def predicted {p : Parameter} (d : Input p) (i : I p) (g : Col p i → ℝ) (row : Nat) (y : Y p i) :=
  hankel (p := p) (i := i) (fun k => d.recordedOutput i k y) g row
private def localCost {p : Parameter} (d : Input p) (x : Plan p) (i : I p) : ℝ :=
  let g := x.coefficient i
  (∑ t : F p, ((∑ y : Y p i, (if y = spacing i then d.spaceWeight else d.speedWeight) *
      (predicted d i g (p.past+t.val) y)^2) +
      d.accelWeight*(hankel (p := p) (i := i) (d.recordedControl i) g (p.past+t.val))^2)) +
  d.coefficientWeight i * (∑ c, (g c)^2) +
  d.mismatchWeight i * (∑ t : H p, ∑ y : Y p i, (predicted d i g t.val y-d.pastOutput i t y)^2)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.subsystems ∧ 0 < p.past ∧ 0 < p.forecast ∧ 0 < d.speedWeight ∧
    0 < d.spaceWeight ∧ 0 < d.accelWeight ∧ d.spacingLow ≤ d.spacingHigh ∧ d.accelLow ≤ d.accelHigh ∧
    ∀ i, let order := p.past+p.forecast+2+2*p.followers i
         2*order-1 ≤ p.samples i ∧ exciting (d.recordedControl i) order ∧
         0 < d.coefficientWeight i ∧ 0 < d.mismatchWeight i
  feasible := fun d x =>
    (∀ i, x.coefficient i = x.copied i ∧
      (∀ t : H p, hankel (p := p) (i := i) (d.recordedControl i) (x.coefficient i) t.val = d.pastControl i t ∧
        hankel (p := p) (i := i) (d.recordedReference i) (x.coefficient i) t.val = d.pastReference i t) ∧
      ∀ t : F p, let row := p.past+t.val
                 (i.val = 0 → hankel (p := p) (i := i) (d.recordedReference i) (x.coefficient i) row = 0) ∧
                 x.spacingError i t = predicted d i (x.coefficient i) row (spacing i) ∧
                 x.acceleration i t = hankel (p := p) (i := i) (d.recordedControl i) (x.coefficient i) row ∧
                 d.spacingLow-d.equilibriumSpacing ≤ x.spacingError i t ∧ x.spacingError i t ≤ d.spacingHigh-d.equilibriumSpacing ∧
                 d.accelLow ≤ x.acceleration i t ∧ x.acceleration i t ≤ d.accelHigh) ∧
    (∀ i j : I p, i.val+1 = j.val → ∀ t : F p,
      hankel (p := p) (i := j) (d.recordedReference j) (x.coefficient j) (p.past+t.val) =
        predicted d i (x.copied i) (p.past+t.val) (lastSpeed i))
  observe := fun _ x => x
  value := fun d x => ∑ i, localCost d x i
  sense := .min
end
end WholeReference
