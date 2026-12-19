import ModelJudge
import Mathlib.Data.Real.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0503 · 针对公开分层网络，采用扰动总长至多四分之一分钟时的精确标称时间递推。False 和 True 分别表示第一、二条线路，四种车程的概率分母为 32。公开策略保留并列最优时的具体选择，表值直接记录准点概率。该递推不覆盖任意连续候车网络。
structure Parameter where
  Station : Type

structure Input (p : Parameter) where
  layers : Nat
  deadline : Nat
  origin : p.Station
  nextStation : (Nat → (p.Station → (Prop → p.Station)))
  weight : (Nat → (p.Station → (Prop → (Nat → Nat))))

structure Plan (p : Parameter) where
  table : (Nat → (p.Station → (Nat → ℝ)))
  takeSecond : (Nat → (p.Station → (Nat → Prop)))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (d.layers > 0) ∧
    (∀ v0 : Nat, ((v0 < d.layers) → (∀ v1 : p.Station, (∀ v2 : Prop, (((((d.weight v0 v1 v2 0) + (d.weight v0 v1 v2 1)) + (d.weight v0 v1 v2 2)) + (d.weight v0 v1 v2 3)) = 32)))))
  feasible := fun d x =>
    (∀ v0 : p.Station, (∀ v1 : Nat, ((x.table d.layers v0 v1) = (if (v1 ≤ d.deadline) then (1 : ℝ) else (0 : ℝ))))) ∧
    (∀ v0 : Nat, ((v0 < d.layers) → (∀ v1 : p.Station, (∀ v2 : Nat, (((x.table v0 v1 v2) = (max ((((((↑((d.weight v0 v1 False 0)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 False) (v2 + 2))) + ((↑((d.weight v0 v1 False 1)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 False) (v2 + 3)))) + ((↑((d.weight v0 v1 False 2)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 False) (v2 + 9)))) + ((↑((d.weight v0 v1 False 3)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 False) (v2 + 10)))) / 32) ((((((↑((d.weight v0 v1 True 0)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 True) (v2 + 4))) + ((↑((d.weight v0 v1 True 1)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 True) (v2 + 5)))) + ((↑((d.weight v0 v1 True 2)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 True) (v2 + 6)))) + ((↑((d.weight v0 v1 True 3)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 True) (v2 + 7)))) / 32))) ∧ ((x.table v0 v1 v2) = (if (x.takeSecond v0 v1 v2) then ((((((↑((d.weight v0 v1 True 0)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 True) (v2 + 4))) + ((↑((d.weight v0 v1 True 1)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 True) (v2 + 5)))) + ((↑((d.weight v0 v1 True 2)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 True) (v2 + 6)))) + ((↑((d.weight v0 v1 True 3)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 True) (v2 + 7)))) / 32) else ((((((↑((d.weight v0 v1 False 0)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 False) (v2 + 2))) + ((↑((d.weight v0 v1 False 1)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 False) (v2 + 3)))) + ((↑((d.weight v0 v1 False 2)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 False) (v2 + 9)))) + ((↑((d.weight v0 v1 False 3)) : ℝ) * (x.table (v0 + 1) (d.nextStation v0 v1 False) (v2 + 10)))) / 32))))))))
  observe := fun _ x => x
  value := fun d x =>
    (x.table 0 d.origin 0)
  sense := .max

end
end WholeReference
