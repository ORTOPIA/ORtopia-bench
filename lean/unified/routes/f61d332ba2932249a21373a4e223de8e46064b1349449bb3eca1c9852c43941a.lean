import JointDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology Interval
namespace H19
attribute [local instance] msT brT
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
lemma block_zero (v : T) (k : ℕ) : block v k 0 = 0 := by simp [block]
lemma block_step (v : T) (k n : ℕ) :
    block v k (n+1) = delay v k + block v (k+1) n := by
  unfold block
  rw [Finset.sum_range_succ']
  simp only [add_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show k + (i+1) = k + 1 + i by omega]
lemma block_nonneg (v : T) (k n : ℕ) : 0 ≤ block v k n := by
  apply Finset.sum_nonneg
  intro i _
  apply neg_nonneg.mpr
  exact Real.log_nonpos (u_mem _).1.le (u_mem _).2
lemma block_measurable (k n : ℕ) : Measurable (fun v : T => block v k n) :=
  Finset.measurable_sum _ (fun _ _ => md _)
lemma joint_head (k : ℕ) (b : ℝ) (L : List (ℝ × ℕ)) (v : T)
    (h : joint k b L v) : b < delay v k := by
  cases L with
  | nil => exact h
  | cons z L => rcases z with ⟨t,n⟩; exact h.1
lemma joint_zero (k : ℕ) (b t : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (L : List (ℝ × ℕ)) (v : T) :
    joint k b ((t,0)::L) v ↔ joint k (b+t) L v := by
  rw [joint, block_zero, sub_zero,Nat.add_zero]
  exact ⟨fun h => h.2.2,fun h =>
    ⟨lt_of_le_of_lt (le_add_of_nonneg_right ht) (joint_head _ _ _ _ h),add_nonneg hb ht,h⟩⟩
lemma joint_step (k n : ℕ) (b t : ℝ) (L : List (ℝ × ℕ)) (v : T) (hh : 0 < delay v (k+1)) :
    joint k b ((t,n+1)::L) v ↔ delay v k ∈ Ioc b (b+t) ∧
      joint (k+1) 0 ((b+t-delay v k,n)::L) v := by
  rw [joint, joint,block_step,zero_add,show k+(n+1) = k+1+n by omega,← sub_sub]
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨⟨ha,by linarith [block_nonneg v (k+1) n]⟩,⟨hh,by linarith,hc⟩⟩
  · rintro ⟨⟨ha,_⟩,⟨_,hb,hc⟩⟩
    exact ⟨ha,by linarith,hc⟩
lemma avoid (i k : ℕ) (h : i < k) (b : ℝ) (L : List (ℝ × ℕ)) :
    Away i {v : T | joint k b L v} := by
  intro v w e
  change joint k b L v ↔ joint k b L w
  induction L generalizing k b with
  | nil =>
    simp only [joint,delay,e k h.ne']
  | cons z L ih =>
    obtain ⟨t,n⟩ := z
    have eq : block v k n = block w k n := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg wait (e _ (by omega))
    rw [joint, joint, eq, show delay v k = delay w k from congrArg wait (e k h.ne'),
      ih (k+n) (by omega)]
lemma joint_meas {α : Type} [MeasurableSpace α] (ξ : α → T) (hξ : Measurable ξ)
    (k : ℕ) (b : α → ℝ) (hb : Measurable b) (L : List (ℝ × ℕ)) :
    MeasurableSet {v : α | joint k (b v) L (ξ v)} := by
  induction L generalizing k b with
  | nil => exact measurableSet_lt hb ((md k).comp hξ)
  | cons z L ih =>
    obtain ⟨t,n⟩ := z
    have ht := hb.add (measurable_const (a:=t))
    have hs := (block_measurable k n).comp hξ
    exact (measurableSet_lt hb ((md k).comp hξ)).inter ((measurableSet_le hs ht).inter
      (ih (k+n) _ (ht.sub hs)))
lemma step_meas (k n : ℕ) (b t : ℝ) (L : List (ℝ × ℕ)) :
    MeasurableSet {z : ℝ × T | joint (k+1) 0 ((b+t-z.1,n)::L) z.2} := by
  let f := fun z : ℝ × T => b + t - z.1
  have hf : Measurable f := measurable_const.sub measurable_fst
  have hs : Measurable (fun z : ℝ × T => block z.2 (k+1) n) := (block_measurable (k+1) n).comp measurable_snd
  have ht : Measurable (fun z => (0:ℝ) + f z) := measurable_const.add hf
  exact (measurableSet_lt measurable_const ((md (k+1)).comp measurable_snd)).inter
    ((measurableSet_le hs ht).inter (joint_meas _ measurable_snd _ _ (ht.sub hs) L))
lemma first (k : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    (base {v | b < delay v k}).toReal = Real.exp (-b) := by
  have eq : base {v | delay v k ≤ b} = ENNReal.ofReal (1 - Real.exp (-b)) := by
    simpa [box,waitCDF,not_lt.mpr hb] using law {k} (fun _ => b)
  have h : {v | b < delay v k} = {v | delay v k ≤ b}ᶜ := by ext; simp
  rw [h,measure_compl (measurableSet_le (md k) measurable_const) (measure_ne_top _ _),
      measure_univ,eq]
  have he := Real.exp_pos (-b)
  have le := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by linarith),sub_sub_cancel,
    ENNReal.toReal_ofReal he.le]

end H19
end
#print axioms H19.first
