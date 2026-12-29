import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp

namespace FiniteReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0505 · 针对式 (2.6) 的有限规模双类双服务台系统，比较累计分配，瞬时份额是存在量。连续性由 Lipschitz 条件与闲置时间等式推出。到达与潜在完工过程、按到达及实际离开史和独立随机源定义的适应性、非负半轴上的积分和期望为共享输入。比较有限成本，不代入布朗极限或阈值策略。
structure Parameter where
  nClass : Nat
  nServer : Nat
  Omega : Type

structure Input (p : Parameter) where
  scale : Nat
  discount : ℝ
  holding : ((Fin p.nClass) → ℝ)
  arrivals : ((Fin p.nClass) → (p.Omega → (ℝ → Int)))
  potential : ((Fin p.nClass) → ((Fin p.nServer) → (p.Omega → (ℝ → Int))))
  adapted : (((Fin p.nClass) → ((Fin p.nServer) → (p.Omega → (ℝ → ℝ)))) → (((Fin p.nClass) → (p.Omega → (ℝ → Int))) → (((Fin p.nClass) → ((Fin p.nServer) → (p.Omega → (ℝ → Int)))) → Prop)))
  integrateTo : (ℝ → ((ℝ → ℝ) → ℝ))
  integral : ((ℝ → ℝ) → ℝ)
  expect : ((p.Omega → ℝ) → ℝ)

structure Plan (p : Parameter) where
  allocation : ((Fin p.nClass) → ((Fin p.nServer) → (p.Omega → (ℝ → ℝ))))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((d.scale > 0) ∧ (d.discount > 0) ∧ (p.nClass = 2) ∧ (p.nServer = 2)) ∧
    (∀ v0 : (Fin p.nClass), (((d.holding v0) > 0) ∧ (∀ v1 : p.Omega, (((d.arrivals v0 v1 0) = 0) ∧ (∀ v2 : (Fin p.nServer), ((d.potential v0 v2 v1 0) = 0))))))
  feasible := fun d x =>
    (∀ v0 : p.Omega, (∀ v1 : (Fin p.nClass), (∀ v2 : (Fin p.nServer), (((x.allocation v1 v2 v0 0) = 0) ∧ (∀ v3 : ℝ, (∀ v4 : ℝ, (((0 ≤ v3) ∧ (v3 ≤ v4)) → (((x.allocation v1 v2 v0 v3) ≤ (x.allocation v1 v2 v0 v4)) ∧ (((x.allocation v1 v2 v0 v4) - (x.allocation v1 v2 v0 v3)) ≤ (v4 - v3)))))))))) ∧
    (∃ v0 : ((Fin p.nClass) → ((Fin p.nServer) → (p.Omega → (ℝ → ℝ)))), (∀ v1 : p.Omega, (∀ v2 : (Fin p.nServer), (∀ v3 : ℝ, ((v3 ≥ 0) → (((∑ v4 : (Fin p.nClass), (v0 v4 v2 v1 v3)) ≤ 1) ∧ (∀ v4 : (Fin p.nClass), (((v0 v4 v2 v1 v3) ≥ 0) ∧ ((x.allocation v4 v2 v1 v3) = (d.integrateTo v3 (v0 v4 v2 v1))))))))))) ∧
    (∀ v0 : p.Omega, (∀ v1 : (Fin p.nServer), (((0 - (∑ v2 : (Fin p.nClass), (x.allocation v2 v1 v0 0))) = 0) ∧ (∀ v2 : ℝ, (∀ v3 : ℝ, (((0 ≤ v2) ∧ (v2 ≤ v3)) → ((v2 - (∑ v4 : (Fin p.nClass), (x.allocation v4 v1 v0 v2))) ≤ (v3 - (∑ v4 : (Fin p.nClass), (x.allocation v4 v1 v0 v3)))))))))) ∧
    (∀ v0 : p.Omega, (∀ v1 : (Fin p.nClass), ((((d.arrivals v1 v0 0) - (∑ v2 : (Fin p.nServer), (d.potential v1 v2 v0 (x.allocation v1 v2 v0 0)))) = 0) ∧ (∀ v2 : ℝ, ((v2 ≥ 0) → (((d.arrivals v1 v0 v2) - (∑ v3 : (Fin p.nServer), (d.potential v1 v3 v0 (x.allocation v1 v3 v0 v2)))) ≥ 0)))))) ∧
    (d.adapted x.allocation d.arrivals (fun v0 : (Fin p.nClass) => (fun v1 : (Fin p.nServer) => (fun v2 : p.Omega => (fun v3 : ℝ => (d.potential v0 v1 v2 (x.allocation v0 v1 v2 v3)))))))
  observe := fun _ x => x
  value := fun d x =>
    (d.expect (fun v0 : p.Omega => (d.integral (fun v1 : ℝ => ((Real.exp ((-d.discount) * v1)) * (∑ v2 : (Fin p.nClass), (((d.holding v2) * (↑(((d.arrivals v2 v0 v1) - (∑ v3 : (Fin p.nServer), (d.potential v2 v3 v0 (x.allocation v2 v3 v0 v1))))) : ℝ)) / (Real.sqrt (↑(d.scale) : ℝ)))))))))
  sense := .min

end
end FiniteReference
