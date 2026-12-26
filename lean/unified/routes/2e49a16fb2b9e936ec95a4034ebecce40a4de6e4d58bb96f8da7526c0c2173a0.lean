import Upgrade
import Mathlib.Analysis.Convex.Function
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open Waiting Set Filter
variable {Ω : Type}
structure Shape (d : GInput (panel Ω)) : Prop where
  data : valid d
  cont : ContinuousOn d.usage (Icc 0 d.cap)
  slope : ∀ t ∈ interior (Icc 0 d.cap), HasDerivAt d.usage (d.marginal t) t
  declining : StrictAntiOn d.marginal (Icc 0 d.cap)
  wc : ContinuousOn d.waitCost (Ici 0)
  derivPos : ∀ t ∈ interior (Ici (0:ℝ)), 0 < deriv d.waitCost t
  convex : ConvexOn ℝ (Ici 0) d.waitCost

theorem shape (d : GInput (panel Ω)) (h : Shape d) : Business d := by
  have dc := h.data.1.2.1
  have cap : d.cap ∈ Icc 0 d.cap := ⟨dc.le,le_rfl⟩
  have pos : 0 < d.usage d.cap := by
    rw [← h.data.1.2.2.1]
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont _ ⟨le_rfl,dc.le⟩ cap dc
    intro t ht
    rw [(h.slope t ht).deriv]
    rw [interior_Icc] at ht
    exact lt_of_le_of_lt h.data.1.2.2.2.2 (h.declining ⟨ht.1.le,ht.2.le⟩ cap ht.2)
  refine ⟨h.data,pos,h.cont,h.slope,h.wc,h.derivPos,?_⟩
  have wm := strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ)) h.wc h.derivPos
  have wz := h.data.1.2.2.2.1
  have wo : 0 < d.waitCost 1 := wz ▸ wm (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (b/d.waitCost 1)] with t ht hb
  have tp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have u : 1 / t * t = (1:ℝ) := by rw [one_div,inv_mul_cancel tp.ne']
  have cv := h.convex.2 (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    (show t ∈ Ici 0 from mem_Ici.mpr tp.le) (sub_nonneg.mpr (show 1/t ≤ 1 by rwa [div_le_iff tp,one_mul]))
    (by positivity : 0 ≤ 1/t) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,u,wz] at cv
  rw [one_div,inv_mul_eq_div] at cv
  have low := (div_le_iff wo).mp hb
  exact low.trans (by rw [mul_comm]; exact (le_div_iff tp).mp cv)

def ref (Ω : Type) :=
  {interpret Ω (gold (panel Ω)) with accepts := fun a => Shape a.raw}
theorem result (Ω : Type) : PlanGraph.Equivalent (ref Ω) (interpret Ω (submitted (panel Ω))) :=
  ⟨rfl,fun a ha => (effective Ω).2 a (shape a.raw ha)⟩
end R15
end
#print axioms R15.result
#check R15.result
