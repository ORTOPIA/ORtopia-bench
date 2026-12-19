import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

/- Assort-MILP (6a)--(15). Retains the linear-fractional approximation
   supplied by the problem. The public assortment records product inclusion. -/
structure Parameter where
  products : Nat
  nests : Nat
  rows : Nat
  pieces : Fin nests → Nat
abbrev ProdId (p : Parameter) := Fin p.products
abbrev Nest (p : Parameter) := Fin p.nests
abbrev Piece {p : Parameter} (n : Nest p) := Fin (p.pieces n)
structure Input (p : Parameter) where
  included : ProdId p → Nest p → Bool
  c : ℝ
  a : ProdId p → Nest p → ℝ
  b : ProdId p → (n : Nest p) → Piece n → ℝ
  d : (n : Nest p) → Piece n → ℝ
  outside : Nest p → ℝ
  utility : ProdId p → ℝ
  alpha : ProdId p → Nest p → ℝ
  lower : Nest p → ℝ
  delta : (n : Nest p) → Piece n → ℝ
  weight : Fin p.rows → ProdId p → ℝ
  bound : Fin p.rows → ℝ
structure Raw (p : Parameter) where
  picked : ProdId p → Bool
  level : (n : Nest p) → Piece n → Bool
  w : ℝ
  xt : ProdId p → ℝ
  yt : (n : Nest p) → Piece n → ℝ
  zt : (n : Nest p) → Piece n → ℝ
  st : ProdId p → (n : Nest p) → Piece n → ℝ
abbrev Plan (p : Parameter) := ProdId p → Bool
abbrev Value (_ : Parameter) := ℝ
private def denom {p : Parameter} (d : Input p) : ℝ := d.c + ∑ n, ∑ k, d.d n k
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def scaled (w u : ℝ) (b : Bool) (z : ℝ) : Prop :=
  w - u*(1-bit b) ≤ z ∧ z ≤ w ∧ 0 ≤ z ∧ z ≤ u*bit b

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Raw p
  accepts := fun d => 0 < d.c ∧ denom d ≠ 0 ∧ 1 / denom d ≤ 1 / d.c
  feasible := fun d x =>
    1 / denom d ≤ x.w ∧ x.w ≤ 1 / d.c ∧
    d.c*x.w + (∑ n, ∑ k, d.d n k*x.zt n k) = 1 ∧
    (∀ n, d.outside n*x.w + (∑ i, if d.included i n then d.alpha i n*d.utility i*x.xt i else 0) =
      d.lower n*x.w + ∑ k, d.delta n k*x.zt n k) ∧
    (∀ n (k j : Piece n), j.val = k.val+1 →
      x.yt n j ≤ x.yt n k ∧ x.yt n k ≤ x.zt n k ∧
      (j.val+1 < p.pieces n → x.zt n j ≤ x.yt n k)) ∧
    (∀ i n k, x.st i n k ≤ x.xt i ∧ x.st i n k ≤ x.zt n k ∧
      x.xt i + x.zt n k - x.w ≤ x.st i n k ∧ 0 ≤ x.st i n k ∧ x.st i n k ≤ x.w) ∧
    (∀ r, (∑ i, d.weight r i*x.xt i) ≤ d.bound r*x.w) ∧
    (∀ i, scaled x.w (1/d.c) (x.picked i) (x.xt i)) ∧
    (∀ n k, scaled x.w (1/d.c) (x.level n k) (x.yt n k) ∧ 0 ≤ x.zt n k ∧ x.zt n k ≤ x.w)
  observe := fun _ x => x.picked
  value := fun d x => (∑ i, ∑ n, d.a i n*x.xt i) + ∑ i, ∑ n, ∑ k, d.b i n k * x.st i n k
  sense := .max
end
end WholeReference
