import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0538 · 固定初始信念，公开量是同时满足双方一致保证的值。历史类型为所有有限行动对序列，每个容差下两项策略和同一门槛先于评价期选择。给定双方策略，用后向递推计算期望平均收益。按一致值唯一性取其最大值，不执行阈值判定。
structure Parameter where
  nState : Nat
  nActA : Nat
  nActB : Nat
  Hist : Type

structure Input (p : Parameter) where
  initial : ((Fin p.nState) → ℝ)
  transition : ((Fin p.nState) → ((Fin p.nActA) → ((Fin p.nActB) → ((Fin p.nState) → ℝ))))
  reward : ((Fin p.nState) → ((Fin p.nActA) → ((Fin p.nActB) → ℝ)))
  emptyHist : p.Hist
  appendPair : (p.Hist → ((Fin p.nActA) → ((Fin p.nActB) → p.Hist)))

structure Plan (p : Parameter) where
  uniformValue : ℝ

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nState > 0) ∧ (p.nActA > 0) ∧ (p.nActB > 0)) ∧
    ((∀ v0 : (Fin p.nState), ((d.initial v0) ≥ 0)) ∧ ((∑ v0 : (Fin p.nState), (d.initial v0)) = 1)) ∧
    (∀ v0 : p.Hist, (∀ v1 : (Fin p.nActA), (∀ v2 : (Fin p.nActB), ((d.appendPair v0 v1 v2) ≠ d.emptyHist)))) ∧
    (∀ v0 : p.Hist, (∀ v1 : (Fin p.nActA), (∀ v2 : (Fin p.nActB), (∀ v3 : p.Hist, (∀ v4 : (Fin p.nActA), (∀ v5 : (Fin p.nActB), (((d.appendPair v0 v1 v2) = (d.appendPair v3 v4 v5)) → ((v0 = v3) ∧ (v1 = v4) ∧ (v2 = v5))))))))) ∧
    (∀ v0 : (p.Hist → Prop), (((v0 d.emptyHist) ∧ (∀ v1 : p.Hist, (∀ v2 : (Fin p.nActA), (∀ v3 : (Fin p.nActB), ((v0 v1) → (v0 (d.appendPair v1 v2 v3))))))) → (∀ v1 : p.Hist, (v0 v1)))) ∧
    (∀ v0 : (Fin p.nState), (∀ v1 : (Fin p.nActA), (∀ v2 : (Fin p.nActB), (((∀ v3 : (Fin p.nState), (((d.transition v0 v1 v2) v3) ≥ 0)) ∧ ((∑ v3 : (Fin p.nState), ((d.transition v0 v1 v2) v3)) = 1)) ∧ ((0 ≤ (d.reward v0 v1 v2)) ∧ ((d.reward v0 v1 v2) ≤ 1)))))) ∧
    (∀ v0 : ℝ, ((v0 > 0) → (∃ v1 : Nat, ((v1 > 0) ∧ (∀ v2 : Nat, ((v2 ≥ v1) → (∀ v3 : (Nat → (Fin p.nActA)), (∀ v4 : (Nat → (Fin p.nActB)), (∀ v5 : (Fin p.nState), (∀ v6 : (Fin p.nState), ((∑ v7 : (Fin p.nState), (abs (((Nat.rec (motive := fun _ => ((Fin p.nState) → ((Fin p.nState) → ℝ))) (fun v8 : (Fin p.nState) => (fun v9 : (Fin p.nState) => (if (v8 = v9) then (1 : ℝ) else (0 : ℝ)))) (fun v8 : Nat => (fun v9 : ((Fin p.nState) → ((Fin p.nState) → ℝ)) => (fun v10 : (Fin p.nState) => (fun v11 : (Fin p.nState) => (∑ v12 : (Fin p.nState), ((v9 v10 v12) * (d.transition v12 (v3 v8) (v4 v8) v11))))))) v2) v5 v7) - ((Nat.rec (motive := fun _ => ((Fin p.nState) → ((Fin p.nState) → ℝ))) (fun v8 : (Fin p.nState) => (fun v9 : (Fin p.nState) => (if (v8 = v9) then (1 : ℝ) else (0 : ℝ)))) (fun v8 : Nat => (fun v9 : ((Fin p.nState) → ((Fin p.nState) → ℝ)) => (fun v10 : (Fin p.nState) => (fun v11 : (Fin p.nState) => (∑ v12 : (Fin p.nState), ((v9 v10 v12) * (d.transition v12 (v3 v8) (v4 v8) v11))))))) v2) v6 v7)))) ≤ (2 * v0))))))))))))
  feasible := fun d x =>
    ((0 ≤ x.uniformValue) ∧ (x.uniformValue ≤ 1)) ∧
    (∀ v0 : ℝ, ((v0 > 0) → (∃ v1 : (p.Hist → ((Fin p.nActA) → ℝ)), (∃ v2 : (p.Hist → ((Fin p.nActB) → ℝ)), (∃ v3 : Nat, ((∀ v4 : p.Hist, ((∀ v5 : (Fin p.nActA), ((v1 v4 v5) ≥ 0)) ∧ ((∑ v5 : (Fin p.nActA), (v1 v4 v5)) = 1))) ∧ (∀ v4 : p.Hist, ((∀ v5 : (Fin p.nActB), ((v2 v4 v5) ≥ 0)) ∧ ((∑ v5 : (Fin p.nActB), (v2 v4 v5)) = 1))) ∧ (v3 > 0) ∧ (∀ v4 : Nat, ((v4 ≥ v3) → ((∀ v5 : (p.Hist → ((Fin p.nActB) → ℝ)), ((∀ v6 : p.Hist, ((∀ v7 : (Fin p.nActB), ((v5 v6 v7) ≥ 0)) ∧ ((∑ v7 : (Fin p.nActB), (v5 v6 v7)) = 1))) → (((∑ v6 : (Fin p.nState), ((d.initial v6) * ((Nat.rec (motive := fun _ => (p.Hist → ((Fin p.nState) → ℝ))) (fun _v7 : p.Hist => (fun _v8 : (Fin p.nState) => (0 : ℝ))) (fun _v7 : Nat => (fun v8 : (p.Hist → ((Fin p.nState) → ℝ)) => (fun v9 : p.Hist => (fun v10 : (Fin p.nState) => (∑ v11 : (Fin p.nActA), (∑ v12 : (Fin p.nActB), (((v1 v9 v11) * (v5 v9 v12)) * ((d.reward v10 v11 v12) + (∑ v13 : (Fin p.nState), ((d.transition v10 v11 v12 v13) * (v8 (d.appendPair v9 v11 v12) v13))))))))))) v4) d.emptyHist v6))) / (↑(v4) : ℝ)) ≥ (x.uniformValue - v0)))) ∧ (∀ v5 : (p.Hist → ((Fin p.nActA) → ℝ)), ((∀ v6 : p.Hist, ((∀ v7 : (Fin p.nActA), ((v5 v6 v7) ≥ 0)) ∧ ((∑ v7 : (Fin p.nActA), (v5 v6 v7)) = 1))) → (((∑ v6 : (Fin p.nState), ((d.initial v6) * ((Nat.rec (motive := fun _ => (p.Hist → ((Fin p.nState) → ℝ))) (fun _v7 : p.Hist => (fun _v8 : (Fin p.nState) => (0 : ℝ))) (fun _v7 : Nat => (fun v8 : (p.Hist → ((Fin p.nState) → ℝ)) => (fun v9 : p.Hist => (fun v10 : (Fin p.nState) => (∑ v11 : (Fin p.nActA), (∑ v12 : (Fin p.nActB), (((v5 v9 v11) * (v2 v9 v12)) * ((d.reward v10 v11 v12) + (∑ v13 : (Fin p.nState), ((d.transition v10 v11 v12 v13) * (v8 (d.appendPair v9 v11 v12) v13))))))))))) v4) d.emptyHist v6))) / (↑(v4) : ℝ)) ≤ (x.uniformValue + v0)))))))))))))
  observe := fun _ x => x
  value := fun _ x =>
    x.uniformValue
  sense := .max

end
end WholeReference
