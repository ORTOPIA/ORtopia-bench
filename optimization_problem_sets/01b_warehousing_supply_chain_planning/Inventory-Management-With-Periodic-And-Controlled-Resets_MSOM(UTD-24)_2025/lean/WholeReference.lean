import ModelJudge
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi

namespace WholeReference
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
abbrev Parameter := Unit
abbrev Path := Nat → ℝ
structure Data where
  paths : Measure Path
  marginal : Measure ℝ
  capacity : ℝ
  gapLimit : Nat
  purchaseCost : ℝ
  flushCost : ℝ
  lostCost : ℝ
  discount : ℝ
  health : ℝ → ℝ
  initialWater : ℝ
  initialAge : Nat
structure Policy where
  action : (n : Nat) → (Fin n → ℝ) → Bool × ℝ
abbrev Input (_ : Parameter) := Data
abbrev Plan (_ : Parameter) := Policy
abbrev Value (_ : Parameter) := ℝ≥0∞
def act (x : Policy) (w : Path) (n : Nat) := x.action n (fun j => w j.val)
def stock (d : Data) (x : Policy) (w : Path) : Nat → ℝ × Nat
  | 0 => (d.initialWater,d.initialAge)
  | n+1 =>
    let s := stock d x w n
    let a := act x w n
    let water := if a.1 then 0 else s.1
    let age := if a.1 then 0 else s.2
    (max (water+a.2-w n) 0,age+1)
def stage (d : Data) (x : Policy) (w : Path) (n : Nat) : ℝ :=
  let s := stock d x w n
  let a := act x w n
  let water := if a.1 then 0 else s.1
  let age := if a.1 then 0 else s.2
  let available := water + a.2
  d.purchaseCost*a.2 - d.lostCost*min (available-w n) 0 +
    d.health (age : ℝ)*(available-max (available-w n) 0) +
    (if a.1 then d.flushCost*s.1 else 0)
def valid (d : Data) : Prop :=
  d.paths univ = 1 ∧ d.marginal univ = 1 ∧ d.marginal (Iio 0) = 0 ∧
  (∀ (t : Finset Nat) (E : Nat → Set ℝ), (∀ j ∈ t, MeasurableSet (E j)) →
    d.paths {w | ∀ j ∈ t, w j ∈ E j} = ∏ j ∈ t, d.marginal (E j)) ∧
  0 < d.gapLimit ∧ d.initialAge ≤ d.gapLimit ∧
  0 ≤ d.initialWater ∧ 0 ≤ d.capacity ∧ 0 ≤ d.purchaseCost ∧ 0 ≤ d.flushCost ∧
  0 ≤ d.lostCost ∧ 0 ≤ d.discount ∧ d.discount < 1 ∧
  (∀ a : ℝ, 0 ≤ a → 0 ≤ d.health a) ∧ MonotoneOn d.health (Ici 0)
def model (_ : Parameter) : ModelJudge.Model Data Policy ℝ≥0∞ where
  Raw := fun _ => Policy
  accepts := valid
  feasible := fun d x => (∀ n, Measurable (x.action n)) ∧
    ∀ n, ∀ᵐ w ∂d.paths, let s := stock d x w n
                       let a := act x w n
                       let water := if a.1 then 0 else s.1
                       0 ≤ s.1 ∧ s.2 ≤ d.gapLimit ∧ 0 ≤ a.2 ∧ a.2 ≤ d.capacity-water
  observe := fun _ x => x
  value := fun d x => ∫⁻ w, ∑' n : Nat, ENNReal.ofReal ((d.discount)^n * stage d x w n) ∂d.paths
  sense := .min
end
end WholeReference
