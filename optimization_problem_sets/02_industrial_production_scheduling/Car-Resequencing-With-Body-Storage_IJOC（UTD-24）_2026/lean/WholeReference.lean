import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  followingCars : Nat
  bodies : Nat
  colours : Nat
  configurations : Nat
  lanes : Nat
  options : Nat
abbrev V (p : Parameter) := Fin (p.followingCars+1)
abbrev B (p : Parameter) := Fin p.bodies
abbrev M (p : Parameter) := Fin p.colours
abbrev J (p : Parameter) := Fin p.configurations
abbrev L (p : Parameter) := Fin p.lanes
abbrev W (p : Parameter) := Fin p.options
structure Input (p : Parameter) where
  demand : B p → M p → J p → Nat
  requirement : J p → W p → ℝ
  colourLimit : Nat
  laneCap : Nat
  bodyCost : ℝ
  colourCost : ℝ
  optionCost : ℝ
structure Plan (p : Parameter) where
  specification : V p → B p → M p → J p → Bool
  lane : V p → L p → Bool
  downstream : V p → V p → Bool
  released : V p → V p → L p → Bool -- entry event, released car, lane
  bodyChange : Fin p.followingCars → ℝ
  colourChange : Fin p.followingCars → ℝ
  configuration : V p → J p → ℝ
  placedConfig : V p → V p → J p → Bool
  deviation : V p → W p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def pos {p : Parameter} (v : V p) : ℝ := (v.val : ℝ)+1
private def carPos {p : Parameter} (x : Plan p) (i : V p) := ∑ j, pos j * bit (x.downstream i j)
private def releases {p : Parameter} (x : Plan p) (i v : V p) := ∑ l, bit (x.released i v l)
private def body {p : Parameter} (x : Plan p) (i : V p) (b : B p) := ∑ m, ∑ j, bit (x.specification i b m j)
private def colour {p : Parameter} (x : Plan p) (i : V p) (m : M p) := ∑ b, ∑ j, bit (x.specification i b m j)
private def ideal {p : Parameter} (d : Input p) (w : W p) : ℝ :=
  (∑ j, d.requirement j w * ∑ b, ∑ m, (d.demand b m j : ℝ)) / ((p.followingCars : ℝ)+1)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∑ b, ∑ m, ∑ j, d.demand b m j) = p.followingCars+1 ∧
    0 < d.colourLimit ∧ 0 < d.laneCap ∧ (∀ j w, 0 ≤ d.requirement j w) ∧
    0 < d.bodyCost ∧ 0 < d.colourCost ∧ 0 < d.optionCost
  feasible := fun d x =>
    (∀ i, (∑ b, ∑ m, ∑ j, bit (x.specification i b m j)) = 1) ∧
    (∀ b m j, (∑ i, bit (x.specification i b m j)) = (d.demand b m j : ℝ)) ∧
    (∀ (v : V p) m, v.val + d.colourLimit ≤ p.followingCars →
      (∑ i : V p, if v ≤ i ∧ i.val ≤ v.val + d.colourLimit then colour x i m else 0) ≤ (d.colourLimit : ℝ)) ∧
    (∀ i : Fin p.followingCars, 0 ≤ x.bodyChange i ∧ 0 ≤ x.colourChange i ∧
      (∀ b, body x i.castSucc b - body x i.succ b ≤ x.bodyChange i) ∧
      (∀ m, colour x i.castSucc m - colour x i.succ m ≤ x.colourChange i)) ∧
    (∀ i, (∑ l, bit (x.lane i l)) = 1 ∧ (∑ v, bit (x.downstream i v)) = 1) ∧
    (∀ v, (∑ i, bit (x.downstream i v)) = 1) ∧
    (∀ i k v l, i < k → (∑ j, if v ≤ j then bit (x.downstream i j) else 0) +
      (∑ j, if j ≤ v then bit (x.downstream k j) else 0) + bit (x.lane i l) + bit (x.lane k l) ≤ 3) ∧
    (∀ i v l, i < v → x.released i v l = false) ∧
    (∀ k v i l, k < v → v ≤ i → bit (x.lane k l) + bit (x.lane v l) + releases x i v - 2 ≤
      ∑ a, if k ≤ a ∧ a < i then releases x a k else 0) ∧
    (∀ i, (∑ v, releases x i v) ≤ 1) ∧ (∀ v, (∑ i, releases x i v) ≤ 1) ∧
    (∀ i, (1 - releases x i i)*pos i + 1 ≤ carPos x i) ∧
    (∀ i : V p, 0 < i.val →
      let target := 1 + ∑ a, if a < i then ∑ v, releases x a v else 0
      let relaxation := ((p.followingCars : ℝ)+1)*(1 - releases x i i)
      target-relaxation ≤ carPos x i ∧ carPos x i ≤ target+relaxation) ∧
    (∀ i v, v < i → 1 - ((p.followingCars : ℝ)+1)*(1 - releases x i v) ≤ carPos x i - carPos x v) ∧
    (∀ i l, (∑ a, if a ≤ i then bit (x.lane a l) - (∑ v, bit (x.released a v l)) else 0) ≤ (d.laneCap : ℝ)) ∧
    (∀ v l, (∑ i, bit (x.released i v l)) ≤ bit (x.lane v l)) ∧
    (∀ i j, x.configuration i j = (∑ b, ∑ m, bit (x.specification i b m j)) ∧
      0 ≤ x.configuration i j ∧ x.configuration i j ≤ 1) ∧
    (∀ i v j, bit (x.placedConfig i v j) ≤ bit (x.downstream i v) ∧ bit (x.placedConfig i v j) ≤ x.configuration i j ∧
      bit (x.downstream i v) + x.configuration i j - 1 ≤ bit (x.placedConfig i v j)) ∧
    (∀ v w, 0 ≤ x.deviation v w ∧
      |(∑ j, d.requirement j w * ∑ a, if a ≤ v then ∑ i, bit (x.placedConfig i a j) else 0) -
        pos v * ideal d w| ≤ x.deviation v w)
  observe := fun _ x => x
  value := fun d x => d.bodyCost*(∑ i, x.bodyChange i) + d.colourCost*(∑ i, x.colourChange i) +
    d.optionCost*(∑ v, ∑ w, x.deviation v w)
  sense := .min
end
end WholeReference
