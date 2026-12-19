import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  generators : Nat
  buses : Nat
  lines : Nat
  segments : Nat
abbrev G (p : Parameter) := Fin p.generators
abbrev B (p : Parameter) := Fin p.buses
abbrev L (p : Parameter) := Fin p.lines
abbrev K (p : Parameter) := Fin p.segments
abbrev T := Fin 24
structure Input (p : Parameter) where
  bus : G p → B p
  demand : B p → T → ℝ
  reserve : T → ℝ
  lower : G p → ℝ
  upper : G p → ℝ
  upRamp : G p → ℝ
  downRamp : G p → ℝ
  upTime : G p → Nat
  downTime : G p → Nat
  segmentCap : G p → K p → ℝ
  startCost : G p → ℝ
  onCost : G p → ℝ
  segmentCost : G p → K p → ℝ
  -- none = base network, some l = contingency of line l
  transfer : Option (L p) → L p → B p → ℝ
  limit : Option (L p) → L p → ℝ
structure Plan (p : Parameter) where
  online : G p → T → Bool
  start : G p → T → Bool
  stop : G p → T → Bool
  reserve : G p → T → ℝ
  output : G p → T → ℝ
  segment : G p → T → K p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def extra {p : Parameter} (x : Plan p) (g : G p) (t : T) : ℝ := ∑ k, x.segment g t k
private def anchor (t : T) (n : Nat) : T :=
  ⟨t.val - n, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩
private def startsIn {p : Parameter} (x : Plan p) (g : G p) (t : T) (n : Nat) : ℝ :=
  ∑ i : T, if i.val ≤ t.val ∧ t.val < i.val + n then bit (x.start g i) else 0
private def net {p : Parameter} (d : Input p) (x : Plan p) (b : B p) (t : T) : ℝ :=
  (∑ g, if d.bus g = b then x.output g t else 0) - d.demand b t
private def flow {p : Parameter} (d : Input p) (x : Plan p) (c : Option (L p)) (l : L p) (t : T) : ℝ :=
  ∑ b, d.transfer c l b * net d x b t

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => ∀ g, 0 < d.upTime g ∧ 0 < d.downTime g
  feasible := fun d x =>
    (∀ t, (∑ g, x.output g t) = ∑ b, d.demand b t) ∧
    (∀ t, d.reserve t ≤ ∑ g, x.reserve g t) ∧
    (∀ g (i : Fin 23),
      let t := i.castSucc
      let cap := (d.upper g - d.lower g) * bit (x.online g t)
      let newOn := bit (x.start g t)
      let nextOff := bit (x.stop g i.succ)
      let used := extra x g t + x.reserve g t
      (1 < d.upTime g → used ≤ cap - (d.upper g - d.upRamp g) * newOn -
        (d.upper g - d.downRamp g) * nextOff) ∧
      (d.upTime g = 1 → used ≤ cap - (d.upper g - d.upRamp g) * newOn -
        max (d.upRamp g - d.downRamp g) 0 * nextOff ∧
        used ≤ cap - (d.upper g - d.downRamp g) * nextOff - max (d.downRamp g - d.upRamp g) 0 * newOn)) ∧
    (∀ g, extra x g 23 + x.reserve g 23 ≤ (d.upper g - d.lower g) * bit (x.online g 23) -
      (d.upper g - d.upRamp g) * bit (x.start g 23)) ∧
    (∀ g (i : Fin 23), x.output g i.succ ≤ x.output g i.castSucc + d.upRamp g ∧
      x.output g i.castSucc - d.downRamp g ≤ x.output g i.succ ∧
      bit (x.online g i.succ) - bit (x.online g i.castSucc) = bit (x.start g i.succ) - bit (x.stop g i.succ)) ∧
    (∀ g t, startsIn x g t (d.upTime g) ≤ bit (x.online g t) ∧
      startsIn x g t (d.downTime g) ≤ 1 - bit (x.online g (anchor t (d.downTime g)))) ∧
    (∀ c l t, -(d.limit c l) ≤ flow d x c l t ∧ flow d x c l t ≤ d.limit c l) ∧
    (∀ g t k, 0 ≤ x.segment g t k ∧ x.segment g t k ≤ d.segmentCap g k) ∧
    (∀ g t, 0 ≤ x.output g t ∧ 0 ≤ x.reserve g t ∧
      x.output g t = d.lower g * bit (x.online g t) + extra x g t) ∧
    (∀ g, x.start g 0 = false ∧ x.stop g 0 = false)
  observe := fun _ x => x
  value := fun d x => ∑ g, ∑ t, (d.startCost g * bit (x.start g t) +
    d.onCost g * bit (x.online g t) + ∑ k, d.segmentCost g k * x.segment g t k)
  sense := .min
end
end WholeReference
