import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0542 · 核对一次选定的实数初始状态及线性成本。对任意逐期凸组合权重和任意自然数时点，递推矩阵作用并检查全部安全不等式，含时点零，不作有限期截断。
structure Parameter where
  nCoord : Nat
  nRule : Nat
  nMatrix : Nat

structure Input (p : Parameter) where
  cost : ((Fin p.nCoord) → ℝ)
  coefficient : ((Fin p.nRule) → ((Fin p.nCoord) → ℝ))
  limit : ((Fin p.nRule) → ℝ)
  matrix : ((Fin p.nMatrix) → ((Fin p.nCoord) → ((Fin p.nCoord) → ℝ)))

structure Plan (p : Parameter) where
  initial : ((Fin p.nCoord) → ℝ)

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun _ =>
    ((p.nCoord > 0) ∧ (p.nMatrix > 0))
  feasible := fun d x =>
    (∀ v0 : (Nat → ((Fin p.nMatrix) → ℝ)), ((∀ v1 : Nat, (((∑ v2 : (Fin p.nMatrix), (v0 v1 v2)) = 1) ∧ (∀ v2 : (Fin p.nMatrix), ((v0 v1 v2) ≥ 0)))) → (∀ v1 : Nat, (∀ v2 : (Fin p.nRule), ((∑ v3 : (Fin p.nCoord), ((d.coefficient v2 v3) * ((Nat.rec (motive := fun _ => ((Fin p.nCoord) → ℝ)) x.initial (fun v4 : Nat => (fun v5 : ((Fin p.nCoord) → ℝ) => (fun v6 : (Fin p.nCoord) => (∑ v7 : (Fin p.nCoord), ((∑ v8 : (Fin p.nMatrix), ((v0 v4 v8) * (d.matrix v8 v6 v7))) * (v5 v7)))))) v1) v3))) ≤ (d.limit v2))))))
  observe := fun _ x => x
  value := fun d x =>
    (∑ v0 : (Fin p.nCoord), ((d.cost v0) * (x.initial v0)))
  sense := .min

end
end WholeReference
