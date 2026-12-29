import ModelJudge
import GeneralInput
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
General feature branch for P0498. Period indices are zero based.
The exogenous primitive randomness comprises exploration uniforms and the
standardized covariance and fitting perturbations. Its joint law is a data
contract, not a candidate-dependent score. The demand likelihood is evaluated
against a supplied base measure (e.g. counting measure on Bernoulli support).
-/
namespace WholeReference
noncomputable section
open Classical MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

structure Parameter where
  periods : Nat
  dim : Nat
  Context : Type
  cap : Nat

abbrev Time (p : Parameter) := Fin p.periods
abbrev Vec (p : Parameter) := Fin p.dim → ℝ
abbrev Mat (p : Parameter) := Matrix (Fin p.dim) (Fin p.dim) ℝ
abbrev Series (p : Parameter) := Time p → ℝ
abbrev Contexts (p : Parameter) := Time p → p.Context
abbrev Seed := ℕ → ℝ

structure Input (p : Parameter) where
  context : Contexts p
  phi : p.Context → ℝ → Vec p
  thetaStar : Vec p
  zeta : ℝ
  m : ℝ → ℝ
  h : ℝ → ℝ
  f : ℝ → ℝ
  base : Measure ℝ
  support : Set ℝ
  boundY : ℝ
  K : ℝ
  G : ℝ
  explore : Nat
  rho : ℝ
  gamma : ℝ
  eps1 : ℝ
  delta1 : ℝ
  eps2 : ℝ
  delta2 : ℝ
  firstRelease : Option (Mat p)
  seedLaw : Measure Seed
  uniform : Seed → Time p → ℝ
  treeNoise : Seed → Time p → Mat p
  fitNoise : Seed → Fin p.cap → Vec p

structure Plan (p : Parameter) where
  price : Contexts p → Series p → Seed → Series p

abbrev Value (_p : Parameter) := ℝ

structure State (p : Parameter) where
  cache : Mat p
  estimate : Vec p
  calls : Nat

structure Raw (p : Parameter) where
  plan : Plan p
  state : Contexts p → Series p → Seed → Time p → State p

variable {p : Parameter}

def design (d : Input p) (x : Contexts p) : P0498.Input p.Context p.periods p.dim where
  context := x
  phi := d.phi
  thetaStar := d.thetaStar

def family (d : Input p) : P0498.DemandFamily := ⟨d.zeta,d.m,d.h,d.f⟩

def mean (d : Input p) (t : Time p) (price : ℝ) :=
  P0498.conditionalMean (design d d.context) t price d.f

def oracle (d : Input p) : ℝ :=
  ∑ t, sSup {v : ℝ | ∃ a : ℝ, P0498.priceOK a ∧ v = a * mean d t a}

def predicted (d : Input p) (a : Series p) : ℝ := ∑ t, a t * mean d t (a t)

def actual (a y : Series p) : ℝ := ∑ t, a t * y t

def density (d : Input p) (a y : Series p) : ℝ :=
  ∏ t, P0498.likelihood (design d d.context).toDesign (family d) t (a t) (y t) d.thetaStar

def records (d : Input p) : Measure (Series p) := Measure.pi (fun _ : Time p => d.base)

def integrand (d : Input p) (x : Plan p) (w : Seed) (y : Series p) : ℝ :=
  let a := x.price d.context y w
  density d a y * (oracle d - predicted d a)

def regret (d : Input p) (x : Plan p) : ℝ :=
  ∫ w, (∫ y, integrand d x w y ∂records d) ∂d.seedLaw

def dataOK (d : Input p) : Prop :=
  0 < p.periods ∧ 0 < p.cap ∧ d.explore ≤ p.periods ∧
  (d.explore = 0 → d.firstRelease.isSome = true) ∧
  P0498.featureBounds (design d d.context) ∧
  0 ≤ d.boundY ∧ (∀ y ∈ d.support, |y| ≤ d.boundY) ∧
  SigmaFinite d.base ∧ MeasurableSet d.support ∧ (∀ᵐ y ∂d.base, y ∈ d.support) ∧
  1 ≤ d.K ∧ 1 ≤ d.G ∧ 1/d.G ≤ d.zeta ∧ d.zeta ≤ d.G ∧
  StrictMono d.f ∧ Continuous (deriv d.f) ∧
  (∀ z, P0498.priceOK (d.f z) ∧ HasDerivAt d.m (d.f z) z ∧
    DifferentiableAt ℝ d.f z ∧ (|z| ≤ 2 → 1/d.K ≤ deriv d.f z ∧ deriv d.f z ≤ d.K)) ∧
  1 ≤ d.rho ∧ 0 < d.gamma ∧ 0 < d.eps1 ∧ 0 < d.eps2 ∧
  0 < d.delta1 ∧ 0 < d.delta2 ∧ d.seedLaw Set.univ = 1 ∧
  (∀ᵐ w ∂d.seedLaw, ∀ t, P0498.priceOK (d.uniform w t))

def depth (p : Parameter) : ℝ := (Nat.log2 (p.periods-1)+1 : Nat)
def covDelta (d : Input p) := d.delta1 / (2 * depth p)
def covSD (d : Input p) :=
  let a := covDelta d
  Real.sqrt (2 * Real.log (1.25/a)) / (d.eps1 / (2 * depth p * Real.log (1/a)))
def fitDelta (d : Input p) := d.delta2 / (2 * p.cap)
def fitEps (d : Input p) := d.eps2 / (2 * Real.sqrt (2 * p.cap * Real.log (1/fitDelta d)))
def fitSD (d : Input p) :=
  (d.boundY + 1) * d.G * Real.sqrt (8 * Real.log (2/fitDelta d) + 4 * fitEps d) / fitEps d

def initial (d : Input p) : State p := ⟨d.rho • (1 : Mat p), fun _ => 0, 0⟩

def release (d : Input p) (x : Contexts p) (a : Series p) (w : Seed) (n : Nat) : Mat p :=
  Matrix.of fun i j => ∑ t : Time p,
    let e := t.val + 1
    let width := Nat.gcd e (2 ^ p.periods)
    if e ≤ n ∧ n < e + width then
      (∑ k : Time p, if e-width ≤ k.val ∧ k.val < e then
        d.phi (x k) (a k) i * d.phi (x k) (a k) j else 0) + covSD d * d.treeNoise w t i j
    else 0

def loss (d : Input p) (x : Contexts p) (a y : Series p) (w : Seed)
    (n : Time p) (c : Fin p.cap) (b : Vec p) : ℝ :=
  (∑ j : Time p, if j.val < n.val then
    -Real.log (P0498.likelihood (design d x).toDesign (family d) j (a j) (y j) b)
    else 0) + max d.rho (2*d.K*d.G / fitEps d) / 2 * P0498.normSq b +
    ∑ i, fitSD d * d.fitNoise w c i * b i

/-- The paper fixes the feature at the actual posted price in this comparison. -/
def score (d : Input p) (s : State p) (v : Vec p) (q : ℝ) : ℝ :=
  min 1 (q * d.f (∑ i, v i * s.estimate i) +
    d.gamma * Real.sqrt (∑ i, ∑ j, v i * s.cache⁻¹ i j * v j))

def transition (d : Input p) (x : Contexts p) (y a : Series p) (w : Seed)
    (s : Time p → State p) (t : Time p) : Prop :=
  let old := if 0 < t.val then s ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ else initial d
  if t.val < d.explore then s t = old ∧ a t = d.uniform w t else
  let R := if t.val = 0 then d.firstRelease.getD 0 else release d x a w t.val
  let A := R + (initial d).cache
  let v := d.phi (x t) (a t)
  (if fire : 2 * old.cache.det < A.det ∧ old.calls < p.cap then
    (s t).cache = A ∧ (s t).calls = old.calls+1 ∧
    P0498.normSq (s t).estimate ≤ 4 ∧
    ∀ b : Vec p, P0498.normSq b ≤ 4 →
      loss d x a y w t ⟨old.calls,fire.2⟩ (s t).estimate ≤ loss d x a y w t ⟨old.calls,fire.2⟩ b
   else s t = old) ∧
  (s t).cache.det ≠ 0 ∧
  ∀ q : ℝ, P0498.priceOK q → score d (s t) v q ≤ score d (s t) v (a t)

def supported (d : Input p) (y : Series p) : Prop := ∀ t, y t ∈ d.support

def causal (d : Input p) (z : Raw p) : Prop :=
  ∀ x y x' y' w t, supported d y → supported d y' →
    x t = x' t →
    (∀ j : Time p, j.val < t.val → x j = x' j ∧ y j = y' j) →
    z.plan.price x y w t = z.plan.price x' y' w t

/-- Restrict tie selection as well as the update itself to released information.
At a fixed seed the optimizer may use the current context, prices and published
statistics, never an unreleased demand record. -/
def releasedOnly (d : Input p) (z : Raw p) : Prop :=
  ∀ (x : Contexts p) y (x' : Contexts p) y' w (t : Time p),
    supported d y → supported d y' → x t = x' t →
    (∀ j : Time p, j.val < t.val →
      z.plan.price x y w j = z.plan.price x' y' w j ∧
      release d x (z.plan.price x y w) w (j.val+1) =
      release d x' (z.plan.price x' y' w) w (j.val+1)) →
    (∀ j : Time p, j.val ≤ t.val → z.state x y w j = z.state x' y' w j) →
    z.plan.price x y w t = z.plan.price x' y' w t

def future (a : Series p) (t : Time p) : Series p :=
  fun u => if t.val < u.val then a u else 0

def privateOffers (d : Input p) (a : Plan p) : Prop :=
  ∀ x y x' y' (t : Time p), supported d y → supported d y' →
    (∀ j, j ≠ t → x j = x' j ∧ y j = y' j) →
    ∀ E : Set (Series p), MeasurableSet E →
    (d.seedLaw {w | future (a.price x y w) t ∈ E}).toReal ≤
      Real.exp (d.eps1+d.eps2) * (d.seedLaw {w | future (a.price x' y' w) t ∈ E}).toReal +
        (d.delta1+d.delta2)

def wellDefined (d : Input p) (a : Plan p) : Prop :=
  (∀ᵐ w ∂d.seedLaw,
    Integrable (integrand d a w) (records d) ∧
    (∫ y, density d (a.price d.context y w) y ∂records d) = 1) ∧
  Integrable (fun w => ∫ y, integrand d a w y ∂records d) d.seedLaw

def feasible (d : Input p) (z : Raw p) : Prop :=
  causal d z ∧ privateOffers d z.plan ∧ releasedOnly d z ∧ wellDefined d z.plan ∧
  ∀ x y, supported d y →
    Measurable (z.plan.price x y) ∧ ∀ᵐ w ∂d.seedLaw, ∀ t,
      P0498.priceOK (z.plan.price x y w t) ∧
      transition d x y (z.plan.price x y w) w (z.state x y w) t

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Raw p
  accepts := dataOK
  feasible := feasible
  observe := fun _ z => z.plan
  value := fun d z => regret d z.plan
  sense := .min

end
end WholeReference
