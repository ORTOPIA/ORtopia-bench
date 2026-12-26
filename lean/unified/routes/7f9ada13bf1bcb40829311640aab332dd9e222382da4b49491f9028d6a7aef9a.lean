import Repair
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
open Moments MeasureTheory

-- 原稿 marginal(s), transport, ball。删除可编码耦合，其他输入逐项不变。
def thin (p : GParam) : GParam := ⟨p.nAsset, Empty⟩

def strip {p : GParam} (d : GInput p) : GInput (thin p) :=
  ⟨d.weight, d.mean, d.covariance, d.alpha, d.radius, d.groundNorm,
   d.isNorm, d.nominal, d.gaussian, d.borel, d.probability, d.finiteFirst,
   Empty.elim, Empty.elim, Empty.elim, Empty.elim, d.infimum⟩

def shrink {p : GParam} (a : Market p) : Market (thin p) :=
  ⟨strip a.raw, a.ν, a.nominal, a.first, Empty.elim⟩

-- 对任意被接受市场，两个同一概率空间上的恒等随机变量给出
-- 零费用对角耦合。空编码仍通过接口输入检查，但任何决策都不再可行。
theorem result {p : GParam} (a : Market p) (ha : (gold p).accepts (realize a))
    (hz : a.raw.groundNorm 0 = 0) :
    (gold (thin p)).accepts (realize (shrink a)) ∧
    (¬ ∃ x, (gold (thin p)).feasible (realize (shrink a)) x) ∧
    (¬ ∃ x, (submitted (thin p)).feasible (realize (shrink a)) x) ∧
    (∃ X Y : V p → V p, Measurable X ∧ Measurable Y ∧
      Measure.map X a.ν = a.ν ∧ Measure.map Y a.ν = a.ν ∧
      Integrable (fun w => a.raw.groundNorm (X w)) a.ν ∧
      Integrable (fun w => a.raw.groundNorm (Y w)) a.ν ∧
      (∫ w, a.raw.groundNorm (X w - Y w) ∂a.ν) = 0) := by
  refine ⟨ha, ?_, ?_, id, id, measurable_id, measurable_id,
    Measure.map_id, Measure.map_id, a.first, a.first, ?_⟩
  · rintro ⟨x, _, π, _⟩
    exact Empty.elim π
  · rintro ⟨x, _, _, π, _⟩
    exact Empty.elim π
  · simp [hz]
end R17
end
#check R17.result
#print axioms R17.result
