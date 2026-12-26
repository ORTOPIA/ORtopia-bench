import SelectedModel
namespace WholeReference
open MeasureTheory Set
noncomputable section
open Classical
-- An absent *price* denotes the upper endpoint +∞.
-- An absent *revenue* denotes an undefined expression, never zero.
abbrev Parameter := Nat
structure Law where
  rate : ℝ
  duration : ℝ
  lower : ℝ
  upper : Option ℝ
  density : ℝ → ℝ
  quantile : ℝ → Option ℝ
abbrev Input (_ : Parameter) := Law
abbrev Plan (_ : Parameter) := ℝ → ℝ
abbrev Value (_ : Parameter) := Option ℝ
def support (d : Law) (x : ℝ) := d.lower ≤ x ∧ ∀ u, d.upper = some u → x ≤ u
def cdf (d : Law) (x : ℝ) := ∫ y in Iic x, d.density y
def legal (d : Law) :=
  0 < d.rate ∧ 0 ≤ d.duration ∧ 0 ≤ d.lower ∧ (∀ u, d.upper = some u → d.lower < u) ∧
  Integrable d.density ∧ Integrable (fun x => x*d.density x) ∧ (∫ x, d.density x) = 1 ∧
  (∀ x, (support d x → 0 < d.density x) ∧ (¬ support d x → d.density x = 0)) ∧
  d.quantile 0 = some d.lower ∧ d.quantile 1 = d.upper ∧
  ∀ a ∈ Icc (0:ℝ) 1,
    (d.quantile a = none ↔ a = 1 ∧ d.upper = none) ∧
    ∀ x : ℝ, d.quantile a = some x ↔ support d x ∧ cdf d x = a
abbrev Path := BoundedPricing.IssuedPath
def term (r y a : ℝ) (price future : Option ℝ) : Option ℝ :=
  match price, future with
  | some z, some f => some (r * Real.exp (r*y) * a * (z+f))
  | _, _ => none
def evaluate (t : ℝ) (g : ℝ → Option ℝ) : Option ℝ :=
  let μ := volume.restrict (Icc 0 t)
  let f := fun x => (g x).getD 0
  if (∀ᵐ x ∂μ, (g x).isSome = true) ∧ Integrable f μ then some (∫ x, f x ∂μ)
  else none
def income (d : Law) (next : ℝ → Option ℝ) (t : ℝ) (x : Path) : Option ℝ :=
  evaluate t (fun s => term d.rate (x.cumulative s) (x.purchase s) (d.quantile (1-x.purchase s)) (next s))
def best (d : Law) : Nat → ℝ → Option ℝ
  | 0, _ => some 0
  | n+1, t =>
    let scores := fun x => income d (best d n) t x
    let S := {v : ℝ | ∃ x, BoundedPricing.pathOK t x ∧ scores x = some v}
    if (∀ x, BoundedPricing.pathOK t x → (scores x).isSome = true) ∧ S.Nonempty ∧ BddAbove S
    then some (sSup S) else none
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Path
  accepts := legal
  feasible := fun d x => BoundedPricing.pathOK d.duration x
  observe := fun _ x s => if 0 ≤ s then x.cumulative s else 0
  value := fun d x => income d (best d p) d.duration x
  sense := .max
end
end WholeReference
