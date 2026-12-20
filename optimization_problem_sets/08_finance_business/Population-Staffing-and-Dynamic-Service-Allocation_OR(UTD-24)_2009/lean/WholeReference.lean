import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0524 · 评测总体规划的固定实数编制与非预知动态分配。时变强度、三个独立时钟、总体期望、几乎处处约定与历史可测性为公共原语。queueOf 给出可行控制下几乎处处唯一的排队过程，并显式核对时间变换、人数平衡及容量。历史样本估计不参与目标。
structure Parameter where
  World : Type
  nClassIdx : Nat
  nPool : Nat
  nActivity : Nat

structure Input (p : Parameter) where
  horizon : ℝ
  poolOf : ((Fin p.nActivity) → (Fin p.nPool))
  classOf : ((Fin p.nActivity) → (Fin p.nClassIdx))
  mu : ((Fin p.nActivity) → ℝ)
  gamma : ((Fin p.nClassIdx) → ℝ)
  penalty : ((Fin p.nClassIdx) → ℝ)
  staffCost : ((Fin p.nPool) → ℝ)
  intensity : (p.World → ((Fin p.nClassIdx) → (ℝ → ℝ)))
  clockA : (p.World → ((Fin p.nClassIdx) → (ℝ → ℝ)))
  clockS : (p.World → ((Fin p.nClassIdx) → (ℝ → ℝ)))
  clockH : (p.World → ((Fin p.nClassIdx) → (ℝ → ℝ)))
  integral : (ℝ → ((ℝ → ℝ) → ℝ))
  expect : ((p.World → ℝ) → ℝ)
  almostSure : ((p.World → Prop) → Prop)
  continuousOn : (ℝ → ((ℝ → ℝ) → Prop))
  pathIntegrable : (ℝ → ((ℝ → ℝ) → Prop))
  cadlag : (ℝ → ((ℝ → ℝ) → Prop))
  finiteExpectation : ((p.World → ℝ) → Prop)
  poissonIndependent : ((p.World → ((Fin p.nClassIdx) → (ℝ → ℝ))) → ((p.World → ((Fin p.nClassIdx) → (ℝ → ℝ))) → ((p.World → ((Fin p.nClassIdx) → (ℝ → ℝ))) → ((p.World → ((Fin p.nClassIdx) → (ℝ → ℝ))) → Prop))))
  queueOf : ((p.World → (ℝ → ((Fin p.nActivity) → ℝ))) → (p.World → ((Fin p.nClassIdx) → (ℝ → ℝ))))
  historyMeasurable : (ℝ → ((p.World → ((Fin p.nClassIdx) → (ℝ → ℝ))) → ((p.World → ((Fin p.nClassIdx) → (ℝ → ℝ))) → ((p.World → ((Fin p.nClassIdx) → (ℝ → ℝ))) → ((p.World → ((Fin p.nClassIdx) → (ℝ → ℝ))) → ((p.World → ℝ) → Prop))))))

structure Plan (p : Parameter) where
  staff : ((Fin p.nPool) → ℝ)
  allocation : (p.World → (ℝ → ((Fin p.nActivity) → ℝ)))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((d.horizon ≥ 0) ∧ (p.nClassIdx > 0) ∧ (p.nPool > 0)) ∧
    (∀ v0 : (Fin p.nActivity), ((d.mu v0) > 0)) ∧
    (∀ v0 : (Fin p.nClassIdx), ((d.gamma v0) > 0)) ∧
    (d.poissonIndependent d.clockA d.clockS d.clockH d.intensity) ∧
    (∀ v0 : (Fin p.nClassIdx), (d.finiteExpectation (fun v1 : p.World => (d.integral d.horizon (d.intensity v1 v0))))) ∧
    (d.almostSure (fun v0 : p.World => (∀ v1 : (Fin p.nClassIdx), ((d.continuousOn d.horizon (d.intensity v0 v1)) ∧ (∀ v2 : ℝ, (((0 ≤ v2) ∧ (v2 ≤ d.horizon)) → ((d.intensity v0 v1 v2) ≥ 0)))))))
  feasible := fun d x =>
    (∀ v0 : (Fin p.nPool), ((x.staff v0) ≥ 0)) ∧
    (d.almostSure (fun v0 : p.World => (∀ v1 : (Fin p.nActivity), ((d.cadlag d.horizon (fun v2 : ℝ => (x.allocation v0 v2 v1))) ∧ (d.pathIntegrable d.horizon (fun v2 : ℝ => (x.allocation v0 v2 v1))))))) ∧
    (∀ v0 : ℝ, (((0 ≤ v0) ∧ (v0 ≤ d.horizon)) → (∀ v1 : (Fin p.nActivity), (d.historyMeasurable v0 d.intensity (fun v2 : p.World => (fun v3 : (Fin p.nClassIdx) => (fun v4 : ℝ => (d.clockA v2 v3 (d.integral v4 (d.intensity v2 v3)))))) (fun v2 : p.World => (fun v3 : (Fin p.nClassIdx) => (fun v4 : ℝ => (d.clockS v2 v3 (d.integral v4 (fun v5 : ℝ => (∑ v6 : (Fin p.nActivity), (if ((d.classOf v6) = v3) then ((d.mu v6) * (x.allocation v2 v5 v6)) else 0)))))))) (fun v2 : p.World => (fun v3 : (Fin p.nClassIdx) => (fun v4 : ℝ => (d.clockH v2 v3 (d.integral v4 (fun v5 : ℝ => ((d.gamma v3) * (d.queueOf x.allocation v2 v3 v5)))))))) (fun v2 : p.World => (x.allocation v2 v0 v1)))))) ∧
    (d.almostSure (fun v0 : p.World => (∀ v1 : ℝ, (((0 ≤ v1) ∧ (v1 ≤ d.horizon)) → ((∀ v2 : (Fin p.nActivity), ((x.allocation v0 v1 v2) ≥ 0)) ∧ (∀ v2 : (Fin p.nPool), ((∑ v3 : (Fin p.nActivity), (if ((d.poolOf v3) = v2) then (x.allocation v0 v1 v3) else 0)) ≤ (x.staff v2))) ∧ (∀ v2 : (Fin p.nClassIdx), (((((d.clockA v0 v2 (d.integral v1 (d.intensity v0 v2))) - (d.clockS v0 v2 (d.integral v1 (fun v3 : ℝ => (∑ v4 : (Fin p.nActivity), (if ((d.classOf v4) = v2) then ((d.mu v4) * (x.allocation v0 v3 v4)) else 0)))))) - (d.clockH v0 v2 (d.integral v1 (fun v3 : ℝ => ((d.gamma v2) * (d.queueOf x.allocation v0 v2 v3)))))) ≥ 0) ∧ ((d.queueOf x.allocation v0 v2 v1) = ((((d.clockA v0 v2 (d.integral v1 (d.intensity v0 v2))) - (d.clockS v0 v2 (d.integral v1 (fun v3 : ℝ => (∑ v4 : (Fin p.nActivity), (if ((d.classOf v4) = v2) then ((d.mu v4) * (x.allocation v0 v3 v4)) else 0)))))) - (d.clockH v0 v2 (d.integral v1 (fun v3 : ℝ => ((d.gamma v2) * (d.queueOf x.allocation v0 v2 v3)))))) - (∑ v3 : (Fin p.nActivity), (if ((d.classOf v3) = v2) then (x.allocation v0 v1 v3) else 0)))) ∧ ((d.queueOf x.allocation v0 v2 v1) ≥ 0))))))))
  observe := fun _ x => x
  value := fun d x =>
    ((∑ v0 : (Fin p.nPool), ((d.staffCost v0) * (x.staff v0))) + (∑ v0 : (Fin p.nClassIdx), ((d.penalty v0) * (d.expect (fun v1 : p.World => (d.clockH v1 v0 (d.integral d.horizon (fun v2 : ℝ => ((d.gamma v0) * (d.queueOf x.allocation v1 v0 v2))))))))))
  sense := .min

end
end WholeReference
