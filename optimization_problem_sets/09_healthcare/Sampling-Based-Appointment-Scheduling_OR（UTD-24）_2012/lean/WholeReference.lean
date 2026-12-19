import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0536 · 采用经验平均目标，每个样本等权。首个预约固定为零，其余预约与虚拟作业的预约组成任意整数向量。由开始时间递推展开，完工时刻是所有前缀起点的预约加后续累计工时的最大值。首项保证非负。
structure Parameter where
  nJob : Nat
  nSample : Nat

structure Input (p : Parameter) where
  duration : ((Fin p.nSample) → ((Fin p.nJob) → Nat))
  maxDuration : ((Fin p.nJob) → Nat)
  underage : ((Fin p.nJob) → ℝ)
  overage : ((Fin p.nJob) → ℝ)

structure Plan (p : Parameter) where
  nextAppointment : ((Fin p.nJob) → Int)

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nJob > 0) ∧ (p.nSample > 0)) ∧
    (∀ v0 : (Fin p.nJob), (((d.underage v0) ≥ 0) ∧ ((d.overage v0) ≥ 0) ∧ (∀ v1 : (Fin p.nSample), ((d.duration v1 v0) ≤ (d.maxDuration v0)))))
  feasible := fun _ _ =>
    True
  observe := fun _ x => x
  value := fun d x =>
    ((∑ v0 : (Fin p.nSample), (∑ v1 : (Fin p.nJob), (((d.overage v1) * (max 0 ((sSup (Set.range (fun v2 : (Fin p.nJob) => (if (v2 ≤ v1) then ((∑ v3 : (Fin p.nJob), (if (((Fin.val v3) + 1) = (Fin.val v2)) then (↑((x.nextAppointment v3)) : ℝ) else (0 : ℝ))) + (∑ v3 : (Fin p.nJob), (if ((v2 ≤ v3) ∧ (v3 ≤ v1)) then (↑((d.duration v0 v3)) : ℝ) else (0 : ℝ)))) else (0 : ℝ))))) - (↑((x.nextAppointment v1)) : ℝ)))) + ((d.underage v1) * (max 0 (-((sSup (Set.range (fun v2 : (Fin p.nJob) => (if (v2 ≤ v1) then ((∑ v3 : (Fin p.nJob), (if (((Fin.val v3) + 1) = (Fin.val v2)) then (↑((x.nextAppointment v3)) : ℝ) else (0 : ℝ))) + (∑ v3 : (Fin p.nJob), (if ((v2 ≤ v3) ∧ (v3 ≤ v1)) then (↑((d.duration v0 v3)) : ℝ) else (0 : ℝ)))) else (0 : ℝ))))) - (↑((x.nextAppointment v1)) : ℝ)))))))) / (↑(p.nSample) : ℝ))
  sense := .min

end
end WholeReference
