import GammaBridge
import Hazard
import Marks
open MeasureTheory Set Classical
open scoped ENNReal Interval
namespace Live491
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

open ArrivalLearning
variable {p : Parameter} (d : Input p) {r : Realization p}
theorem firstHit (hr : admissible d r) (sign : ℝ) :
    Gamma.FirstSale d r sign (future d r sign) := by
  refine ⟨rfl,future_measurable d hr sign,?_,?_⟩
  · intro h b _ _
    exact future_empty d hr sign h _ le_rfl
  intro i b h hb hh
  let f := r.exposure i b
  let accept := fun t => q d r i (f t)
  let earn := fun n t => A d r sign h i n (f t)
  let total := fun n t => T d r sign h i n (f t)
  have mf : Measurable f := (hr i).2.1.comp (measurable_const.prod_mk measurable_id)
  have mprice : Measurable (fun t => r.price i (f t)) := (hr i).1.comp mf
  have mq : Measurable accept :=
    (measurable_const.mul (mprice.max measurable_const)).exp
  have bq (t : ℝ) : 0 ≤ accept t ∧ accept t ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.valid.2.1.le) (le_max_right _ _))⟩
  have mm (l n : ℕ) : Measurable (fun t => term d r sign h ⟨l,0,f t,0⟩ n) :=
    measurable_term d hr sign (s:=fun t => ⟨l,0,f t,0⟩) (h:=fun _ => h)
      ⟨measurable_const,measurable_const,mf,measurable_const⟩ measurable_const n
  have me (n : ℕ) : Measurable (earn n) := by
    cases n with
    | zero => exact (measurable_const.mul mprice).ennreal_ofReal
    | succ k => exact mm (i.val+1) k
  have mt (n : ℕ) : Measurable (total n) := mm i.val n
  have eq (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
      r.exposure i (f s) u = f (s + u) := ((hr i).2.2.2 b s u hb hs hu).symm
  have zero (s : ℝ) (hs : 0 ≤ s) : total 0 s = ∫⁻ u in Ioi (0:ℝ), intensityAt h d.discount u *
       (ENNReal.ofReal (accept (s+u)) * earn 0 (s+u)) := by
    refine (T_zero d hr sign h hh i (f s)).trans ?_
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    rw [eq s u hs (show 0 < u from hu).le]
    rfl
  have step (n : ℕ) (s : ℝ) (hs : 0 ≤ s) : total (n+1) s =
      ∫⁻ u in Ioi (0:ℝ), intensityAt h d.discount u *
       (ENNReal.ofReal (accept (s+u)) * earn (n+1) (s+u) +
        ENNReal.ofReal (1-accept (s+u)) * total n (s+u)) := by
    refine (T_succ d hr sign h hh i n (f s)).trans ?_
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
    rw [eq s u hs (show 0 < u from hu).le]
    rfl
  have first := hazard h d.discount hh accept mq bq earn total me mt zero step
  have start : f 0 = b := by simpa only [intervalIntegral.integral_same,add_zero] using (hr i).2.2.1 b 0 hb le_rfl
  have beginning : (∑' n, total n 0) = future d r sign h ⟨i.val,0,b,0⟩ := by
    dsimp only [total]
    rw [start]
    rfl
  rw [← beginning,first,Measure.restrict_congr_set Ioi_ae_eq_Ici,← lintegral_indicator _ measurableSet_Ici]
  apply lintegral_congr
  intro t
  by_cases ht : 0 ≤ t
  · rw [Set.indicator_of_mem (show t ∈ Ici (0:ℝ) from ht),Gamma.gain,if_pos ht]
    have time : cumulative accept t = f t - b := by
      change _ = r.exposure i b t - b
      rw [(hr i).2.2.1 b t hb ht,add_sub_cancel_left]
      rfl
    rw [time,tsum_eq_zero_add' (f:=fun m => earn m t) ENNReal.summable]
    rfl
  · rw [Set.indicator_of_not_mem (show t ∉ Ici (0:ℝ) from ht),Gamma.gain,if_neg ht]

theorem complete (p : GParam) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  apply Gamma.equivalent
  intro a r hr s
  exact ⟨future a r (Gamma.side s),firstHit a hr (Gamma.side s)⟩

end
end Live491
#print axioms Live491.firstHit
#print axioms Live491.complete

