import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

-- The no-symbol problem allows response functions. Affine response data are
-- still representable by supplying their exact recession values at scale zero.
structure Parameter where
  decisions : Nat
  uncertainty : Nat
  resources : Nat
  otherRequirements : Nat
  otherSamples : Nat
abbrev V (p : Parameter) := Fin p.decisions → ℝ
abbrev U (p : Parameter) := Fin p.uncertainty → ℝ
abbrev I (p : Parameter) := Fin (p.otherRequirements+1)
abbrev J (p : Parameter) := Fin (p.otherSamples+1)
structure Input (p : Parameter) where
  cost : V p
  resource : Fin p.resources → V p
  capacity : Fin p.resources → ℝ
  response : I p → V p → U p
  limit : I p → V p → ℝ
  responseAtZero : I p → V p → U p
  limitAtZero : I p → V p → ℝ
  sample : J p → U p
  dualNorm : U p → ℝ
  radius : ℝ
  risk : ℝ
  lowerBound : ℝ
structure Plan (p : Parameter) where
  purchase : V p
  selectedPart : J p → V p
  otherPart : J p → V p
  keep : J p → Bool
  reserve : ℝ
  margin : J p → ℝ
  adjustment : J p → ℝ
  epigraph : ℝ
abbrev Value (_ : Parameter) := ℝ
def dot {n : Nat} (a b : Fin n → ℝ) := ∑ i, a i * b i
def bit (b : Bool) : ℝ := if b then 1 else 0
def lhs {p : Parameter} (d : Input p) (i : I p) (v : V p) (z : ℝ) : U p :=
  if z = 0 then d.responseAtZero i v else fun c => z * d.response i (fun j => v j / z) c
def rhs {p : Parameter} (d : Input p) (i : I p) (v : V p) (z : ℝ) :=
  if z = 0 then d.limitAtZero i v else z * d.limit i (fun j => v j / z)
def inPoly {p : Parameter} (d : Input p) (x : V p) (z : ℝ) :=
  ∀ l, dot (d.resource l) x ≤ d.capacity l*z
-- Joint limit on the positive-scale domain. Finite coordinates use the sup metric.
def approach {p : Parameter} (d : Input p) (v q : V p) (t δ : ℝ) :=
  0 < t ∧ t < δ ∧ (∀ j, |q j - v j| < δ) ∧ inPoly d (fun j => q j / t) 1
def closedAtZero {p : Parameter} (d : Input p) :=
  ∀ v, inPoly d v 0 →
    (∀ δ : ℝ, 0 < δ → ∃ q t, approach d v q t δ) ∧
    ∀ i : I p, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ q t, approach d v q t δ →
        (∀ c, |lhs d i q t c - d.responseAtZero i v c| < ε) ∧
        |rhs d i q t - d.limitAtZero i v| < ε
-- A nonnegative integer m satisfies m ≤ floor(N ε) exactly when its real value satisfies m ≤ N ε.
def keepsEnough {p : Parameter} (d : Input p) (keep : J p → Bool) :=
  ((∑ j, (1-bit (keep j))) + (if 0 < d.radius then 1 else 0)) ≤ (((p.otherSamples+1 : Nat) : ℝ)*d.risk)
def riskRow {p : Parameter} (d : Input p) (norm reserve : ℝ) (a : J p → ℝ) :=
  d.radius*norm-d.risk*reserve ≤ (∑ j, a j)/((p.otherSamples+1 : Nat) : ℝ)
private def originalPoint {p : Parameter} (d : Input p) (x : V p) : Prop :=
  inPoly d x 1 ∧ ∃ (keep : J p → Bool) (normBound reserve : ℝ) (s y : J p → ℝ),
    0 < normBound ∧ d.dualNorm (lhs d 0 x 1) ≤ normBound ∧ 0 ≤ reserve ∧ keepsEnough d keep ∧ riskRow d normBound reserve y ∧
    ∀ j, 0 ≤ s j ∧ y j ≤ 0 ∧ y j+reserve ≤ s j ∧
      (if keep j then ∀ i, s j ≤ rhs d i x 1 - dot (lhs d i x 1) (d.sample j) else s j = 0)
private def normData {p : Parameter} (n : U p → ℝ) : Prop :=
  (∀ x, 0 ≤ n x ∧ (n x = 0 ↔ ∀ i, x i = 0)) ∧
  (∀ x y : U p, n (fun i => x i+y i) ≤ n x+n y) ∧
  (∀ a : ℝ, ∀ x : U p, n (fun i => a*x i) = abs a*n x)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.radius ∧ 0 ≤ d.risk ∧ d.risk ≤ 1 ∧ normData d.dualNorm ∧ closedAtZero d ∧
    (∀ x, inPoly d x 1 → ∀ i, d.dualNorm (lhs d i x 1) = d.dualNorm (lhs d 0 x 1)) ∧
    (∀ x, originalPoint d x → d.lowerBound ≤ dot d.cost x)
  feasible := fun d x =>
    keepsEnough d x.keep ∧ 0 ≤ x.reserve ∧ riskRow d (d.dualNorm (lhs d 0 x.purchase 1)) x.reserve x.adjustment ∧
    ∀ j, let z := bit (x.keep j); let u := x.selectedPart j; let w := x.otherPart j
         dot d.cost u+d.lowerBound*(1-z) ≤ x.epigraph ∧ dot d.cost w+d.lowerBound*z ≤ x.epigraph ∧
         inPoly d u z ∧ inPoly d w (1-z) ∧ (∀ i, x.purchase i = u i+w i) ∧
         0 ≤ x.margin j ∧ x.adjustment j ≤ 0 ∧ x.adjustment j+x.reserve ≤ x.margin j ∧
         ∀ i, dot (lhs d i u z) (d.sample j)+x.margin j ≤ rhs d i u z
  observe := fun _ x => x
  value := fun _ x => x.epigraph
  sense := .min
end
end WholeReference
