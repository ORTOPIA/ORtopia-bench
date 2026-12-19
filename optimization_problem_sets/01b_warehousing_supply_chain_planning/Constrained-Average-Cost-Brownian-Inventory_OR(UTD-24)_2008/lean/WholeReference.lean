import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0523 · 检查有界库存控制带 (q,Q,S) 的直接优化，三项依次对应 refill、retain、trigger。式 (39) 按零漂移与非零漂移分支计算长期平均费用，零漂移分支使用同一单位时间方差。
abbrev Parameter := Unit

structure Input (p : Parameter) where
  capacity : ℝ
  upBound : ℝ
  downBound : ℝ
  variance : ℝ
  startUp : ℝ
  startDown : ℝ
  holding : ℝ
  drift : ℝ
  unitUp : ℝ
  unitDown : ℝ

structure Plan (p : Parameter) where
  refill : ℝ
  retain : ℝ
  trigger : ℝ

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (d.capacity > 0) ∧
    (d.upBound > 0) ∧
    (d.downBound > 0) ∧
    (d.variance > 0) ∧
    (d.startUp > 0) ∧
    (d.startDown > 0) ∧
    (d.holding > 0) ∧
    (d.unitUp ≥ 0) ∧
    (d.unitDown ≥ 0)
  feasible := fun d x =>
    (x.refill > 0) ∧
    (x.refill ≤ x.retain) ∧
    (x.retain < x.trigger) ∧
    (x.trigger ≤ d.capacity) ∧
    (x.refill ≤ d.upBound) ∧
    ((x.trigger - x.retain) ≤ d.downBound)
  observe := fun _ x => x
  value := fun d x =>
    (if (d.drift = 0) then ((((d.holding * ((((3 * (x.trigger ^ (2 : Nat))) - ((3 * x.trigger) * (x.trigger - x.retain))) + ((x.trigger - x.retain) ^ (2 : Nat))) - (x.refill ^ (2 : Nat)))) / (3 * (((2 * x.trigger) - (x.trigger - x.retain)) - x.refill))) + ((((d.startUp / x.refill) + d.unitUp) * d.variance) / (((2 * x.trigger) - (x.trigger - x.retain)) - x.refill))) + ((((d.startDown / (x.trigger - x.retain)) + d.unitDown) * d.variance) / (((2 * x.trigger) - (x.trigger - x.retain)) - x.refill))) else ((d.holding * ((((((x.trigger ^ (2 : Nat)) - (x.retain ^ (2 : Nat))) * ((Real.exp ((-((2 * d.drift) / d.variance)) * x.refill)) - 1)) - ((x.refill ^ (2 : Nat)) * ((Real.exp ((-((2 * d.drift) / d.variance)) * x.trigger)) - (Real.exp ((-((2 * d.drift) / d.variance)) * x.retain))))) / (2 * (((x.trigger - x.retain) * ((Real.exp ((-((2 * d.drift) / d.variance)) * x.refill)) - 1)) - (x.refill * ((Real.exp ((-((2 * d.drift) / d.variance)) * x.trigger)) - (Real.exp ((-((2 * d.drift) / d.variance)) * x.retain))))))) - (d.variance / (2 * d.drift)))) + (((((d.startDown + (d.unitDown * (x.trigger - x.retain))) * ((Real.exp ((-((2 * d.drift) / d.variance)) * x.refill)) - 1)) + ((d.startUp + (d.unitUp * x.refill)) * ((Real.exp ((-((2 * d.drift) / d.variance)) * x.trigger)) - (Real.exp ((-((2 * d.drift) / d.variance)) * x.retain))))) * d.drift) / (((x.trigger - x.retain) * ((Real.exp ((-((2 * d.drift) / d.variance)) * x.refill)) - 1)) - (x.refill * ((Real.exp ((-((2 * d.drift) / d.variance)) * x.trigger)) - (Real.exp ((-((2 * d.drift) / d.variance)) * x.retain))))))))
  sense := .min

end
end WholeReference
