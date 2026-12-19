import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0543 · 在整数矩阵上逐项核对实系数测量等式与总成本，非对角位置分别计入。要求对称和任意实向量的二次型非负，全部二阶子式为零刻画秩至多一，零矩阵不被排除。
structure Parameter where
  nAxis : Nat
  nMeasureRow : Nat

structure Input (p : Parameter) where
  cost : ((Fin p.nAxis) → ((Fin p.nAxis) → ℝ))
  coefficient : ((Fin p.nMeasureRow) → ((Fin p.nAxis) → ((Fin p.nAxis) → ℝ)))
  target : ((Fin p.nMeasureRow) → ℝ)

structure Plan (p : Parameter) where
  entry : ((Fin p.nAxis) → ((Fin p.nAxis) → Int))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun _ =>
    (p.nAxis > 0)
  feasible := fun d x =>
    (∀ v0 : (Fin p.nAxis), (∀ v1 : (Fin p.nAxis), ((x.entry v0 v1) = (x.entry v1 v0)))) ∧
    (∀ v0 : (Fin p.nMeasureRow), ((∑ v1 : (Fin p.nAxis), (∑ v2 : (Fin p.nAxis), ((d.coefficient v0 v1 v2) * (↑((x.entry v1 v2)) : ℝ)))) = (d.target v0))) ∧
    (∀ v0 : ((Fin p.nAxis) → ℝ), ((∑ v1 : (Fin p.nAxis), (∑ v2 : (Fin p.nAxis), (((v0 v1) * (↑((x.entry v1 v2)) : ℝ)) * (v0 v2)))) ≥ 0)) ∧
    (∀ v0 : (Fin p.nAxis), (∀ v1 : (Fin p.nAxis), (∀ v2 : (Fin p.nAxis), (∀ v3 : (Fin p.nAxis), (((x.entry v0 v2) * (x.entry v1 v3)) = ((x.entry v0 v3) * (x.entry v1 v2)))))))
  observe := fun _ x => x
  value := fun d x =>
    (∑ v0 : (Fin p.nAxis), (∑ v1 : (Fin p.nAxis), ((d.cost v0 v1) * (↑((x.entry v0 v1)) : ℝ))))
  sense := .min

end
end WholeReference
