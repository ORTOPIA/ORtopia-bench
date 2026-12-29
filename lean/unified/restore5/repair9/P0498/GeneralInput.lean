import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
P0498, general features from mathematical_model.tex, lines 29–46 and 60–67.
This module adds the input layer and its deterministic evaluations. It does not
replace the privacy mechanism, distributional assumptions or the benchmark judge.
-/
namespace P0498
noncomputable section
open scoped BigOperators

abbrev Features (d : Nat) := Fin d → ℝ

/-- The context type and dimension are unrestricted. The seller sees context
and the feature map, but does not observe the true coefficient. -/
structure Design (X : Type) (periods d : Nat) where
  context : Fin periods → X
  phi : X → ℝ → Features d

structure Input (X : Type) (periods d : Nat) extends Design X periods d where
  thetaStar : Features d

/-- Abstract demand-family functions. The likelihood is evaluated on supported
outcomes. The intended link f is the derivative of m. -/
structure DemandFamily where
  zeta : ℝ
  m : ℝ → ℝ
  h : ℝ → ℝ
  f : ℝ → ℝ

variable {X : Type} {T d : Nat}

def priceOK (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1

def normSq (v : Features d) : ℝ := ∑ j, (v j)^2

/-- Only the dimension and Euclidean norm conditions, not a sufficient
condition for likelihood normalization, noise, or privacy. -/
def featureBounds (a : Input X T d) : Prop :=
  0 < d ∧ normSq a.thetaStar ≤ 1 ∧
  ∀ x : X, ∀ p : ℝ, priceOK p → normSq (a.phi x p) ≤ 1

def feature (a : Design X T d) (t : Fin T) (posted : ℝ) : Features d :=
  a.phi (a.context t) posted

def linearIndex (a : Design X T d) (t : Fin T) (posted : ℝ) (b : Features d) : ℝ :=
  ∑ j, feature a t posted j * b j

def trueIndex (a : Input X T d) (t : Fin T) (posted : ℝ) : ℝ :=
  linearIndex a.toDesign t posted a.thetaStar

def conditionalMean (a : Input X T d) (t : Fin T) (posted : ℝ) (f : ℝ → ℝ) : ℝ :=
  f (trueIndex a t posted)

def likelihood (a : Design X T d) (family : DemandFamily)
    (t : Fin T) (posted y : ℝ) (b : Features d) : ℝ :=
  let z := linearIndex a t posted b
  Real.exp (family.zeta * (y * z - family.m z) + family.h y)

theorem observedFeatureBound {a : Input X T d} (h : featureBounds a)
    (t : Fin T) {p : ℝ} (hp : priceOK p) : normSq (feature a.toDesign t p) ≤ 1 :=
  h.2.2 (a.context t) p hp

/-- Coordinate representation of the scalar benchmark on its nine-point grid.
No such grid is imposed by the general model. -/
def scalar (c : Fin T → Fin 9) (theta : ℝ) : Input (Fin 9) T 1 where
  context := c
  phi := fun x _ _ => (1 + (x.val : ℝ) / 8) / 2
  thetaStar := fun _ => theta

theorem scalarIndex (c : Fin T → Fin 9) (theta : ℝ) (t : Fin T) (p : ℝ) :
    trueIndex (scalar c theta) t p = (1 + ((c t).val : ℝ) / 8) / 2 * theta := by
  simp [trueIndex, linearIndex, feature, scalar]

end
end P0498
