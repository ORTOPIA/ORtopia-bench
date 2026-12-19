import ModelJudge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
namespace PrivateScalarPricing
noncomputable section
open scoped BigOperators
structure Parameter where
  periods : Nat
  explore : Nat
  cap : Nat
  limits : 2 ≤ periods ∧ 1 ≤ explore ∧ explore ≤ periods ∧ 0 < cap
abbrev T (p : Parameter) := Fin p.periods
structure Marks (p : Parameter) where
  explore : T p → ℝ
  buy : T p → ℝ
  tree : T p → ℝ
  fit : Fin p.cap → ℝ
  uniforms : ∀ t, 0 ≤ explore t ∧ explore t ≤ 1 ∧ 0 ≤ buy t ∧ buy t < 1
structure Input (p : Parameter) where
  context : T p → Fin 9
  endpoints : (∃ t, (context t).val = 0) ∧ (∃ t, (context t).val = 8)
  theta : ℝ
  rho : ℝ
  gamma : ℝ
  eps1 : ℝ
  eps2 : ℝ
  delta1 : ℝ
  delta2 : ℝ
  valid : 0 < theta ∧ theta ≤ 1 ∧ 1 ≤ rho ∧ 0 < gamma ∧ 0 < eps1 ∧ 0 < eps2 ∧
    0 < delta1 ∧ delta1 < 1 ∧ 0 < delta2 ∧ delta2 < 1
  marks : Fin 128 → Marks p
def feature {p} (d : Input p) (t : T p) : ℝ := (1 + ((d.context t).val : ℝ)/8)/2
def logistic (z : ℝ) : ℝ := 1/(1+Real.exp (-z))
def depth (p : Parameter) : ℝ := (Nat.log2 (p.periods-1)+1 : Nat)
def covDelta {p} (d : Input p) := d.delta1/(2*depth p)
def covEps {p} (d : Input p) := d.eps1/(2*depth p*Real.log (1/covDelta d))
def covSD {p} (d : Input p) := Real.sqrt (2*Real.log ((5/4)/covDelta d))/covEps d
def fitDelta {p} (d : Input p) := d.delta2/(2*(p.cap:ℝ))
def fitEps {p} (d : Input p) := d.eps2/(2*Real.sqrt (2*(p.cap:ℝ)*Real.log (1/fitDelta d)))
def fitSD {p} (d : Input p) := 2*Real.sqrt (8*Real.log (2/fitDelta d)+4*fitEps d)/fitEps d
def ridge {p} (d : Input p) := max d.rho (2*(2+Real.exp 2+Real.exp (-2))/fitEps d)
def blockWidth (p : Parameter) (t : T p) := Nat.gcd (t.val+1) (2^p.periods)
/-- The currently active dyadic blocks are those ending e with e ≤ n < e + lowbit(e). -/
def release {p} (d : Input p) (w : Marks p) (n : Nat) : ℝ := ∑ t : T p,
  let e := t.val+1
  let width := blockWidth p t
  if e ≤ n ∧ n < e+width then
    (∑ j : T p, if e-width ≤ j.val ∧ j.val < e then (feature d j)^2 else 0) + covSD d*w.tree t
  else 0
structure Trace (p : Parameter) where
  price : T p → ℝ
  sale : T p → Bool
  cache : T p → ℝ
  estimate : T p → ℝ
  calls : T p → Nat
def previous {p} {α : Type} (field : T p → α) (initial : α) (t : T p) : α :=
  if 0 < t.val then field ⟨t.val-1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ else initial
def score {p} (d : Input p) (x : Trace p) (t : T p) (quote : ℝ) :=
  min 1 (quote*logistic (feature d t*x.estimate t) + d.gamma*feature d t/Real.sqrt (x.cache t))
theorem topScore {p} (d : Input p) (x : Trace p) (t : T p) (q : ℝ) (hq : q ≤ 1) :
    score d x t q ≤ score d x t 1 := by
  apply min_le_min_left
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right hq
  unfold logistic
  positivity
def disutility {p} (d : Input p) (w : Marks p) (x : Trace p) (t : T p) (i : Fin p.cap) (u : ℝ) :=
  (∑ j : T p, if j.val < t.val then
    Real.log (1+Real.exp (feature d j*u)) - (if x.sale j then feature d j*u else 0) else 0) +
    ridge d*u^2/2 + fitSD d*w.fit i*u
def realizes {p} (d : Input p) (w : Marks p) (x : Trace p) : Prop := ∀ t : T p,
  let c := previous x.cache d.rho t
  let u := previous x.estimate 0 t
  let n := previous x.calls 0 t
  let candidate := d.rho + release d w t.val
  (if trigger : p.explore ≤ t.val ∧ 2*c < candidate ∧ n < p.cap then
    x.cache t = candidate ∧ x.calls t = n+1 ∧ -2 ≤ x.estimate t ∧ x.estimate t ≤ 2 ∧
      ∀ v : ℝ, -2 ≤ v → v ≤ 2 → disutility d w x t ⟨n,trigger.2.2⟩ (x.estimate t) ≤
        disutility d w x t ⟨n,trigger.2.2⟩ v
    else x.cache t = c ∧ x.calls t = n ∧ x.estimate t = u) ∧
  x.price t = (if t.val < p.explore then w.explore t else 1) ∧
  x.sale t = decide (w.buy t < logistic (feature d t*d.theta))
/-- Common exploration quotes give identical public prices after an arbitrary replacement of private records. -/
theorem samePublicPrices {p} (d d' : Input p) (w w' : Marks p) (x x' : Trace p)
    (h : realizes d w x) (h' : realizes d' w' x') (shared : w.explore = w'.explore) :
    x.price = x'.price := by
  funext t
  exact ((h t).2.1).trans (by rw [shared, (h' t).2.1])
def oracle {p} (d : Input p) : ℝ := ∑ t, logistic (feature d t*d.theta)
def loss {p} (d : Input p) : ℝ := ∑ t : T p, if t.val < p.explore then logistic (feature d t*d.theta)/2 else 0
def regretVariance {p} (d : Input p) : ℝ :=
  ∑ t : T p, if t.val < p.explore then (logistic (feature d t*d.theta))^2/12 else 0
def receipts {p} (x : Trace p) : ℝ := ∑ t, if x.sale t then x.price t else 0
def predictable {p} (d : Input p) (x : Trace p) : ℝ := ∑ t, x.price t * logistic (feature d t*d.theta)
abbrev Plan (p : Parameter) := Fin 128 → Trace p
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => ∀ j, realizes d (d.marks j) (x j)
  observe := fun _ x => x
  value := fun d _ => oracle d - loss d
  sense := .max
end
end PrivateScalarPricing
