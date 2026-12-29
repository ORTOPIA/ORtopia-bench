import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

noncomputable section

namespace QueueWitness

open BrownianQueue MeasureTheory ProbabilityTheory Filter Classical
open scoped BigOperators ENNReal NNReal Topology
attribute [local instance] Classical.propDecidable

-- A rational-orbit selector gives a control whose time dependence is nonmeasurable.
private def orbit (x : ℝ) : Set ℝ :=
  {y | y ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, y = (q : ℝ) + x}

private def pick (s : Set ℝ) : ℝ :=
  if h : s.Nonempty then Classical.choose h else 0

private lemma pick_mem {s : Set ℝ} (h : s.Nonempty) : pick s ∈ s := by
  unfold pick
  rw [dif_pos h]
  exact Classical.choose_spec h

private lemma orbit_eq {x y : ℝ} {q : ℚ} (h : y = (q : ℝ) + x) :
    orbit y = orbit x := by
  ext z
  constructor
  · rintro ⟨hz, r, hr⟩
    refine ⟨hz, r + q, ?_⟩
    rw [hr, h, Rat.cast_add, add_assoc]
  · rintro ⟨hz, r, hr⟩
    refine ⟨hz, r - q, ?_⟩
    rw [hr, h, Rat.cast_sub]
    ring

private def chosen : Set ℝ :=
  {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ pick (orbit x) = x}

private def shift (q : ℚ) : Set ℝ :=
  (fun x : ℝ => (q : ℝ) + x) ⁻¹' chosen

private lemma cover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ q : ℚ, shift q := by
  intro x hx
  have hn : (orbit x).Nonempty := ⟨x, hx, 0, by simp⟩
  obtain ⟨hy, q, hq⟩ := pick_mem hn
  apply Set.mem_iUnion.mpr
  refine ⟨q, ?_⟩
  change (q : ℝ) + x ∈ chosen
  rw [← hq]
  exact ⟨hy, congrArg pick (orbit_eq hq)⟩

private lemma shifts_disjoint {p q : ℚ} (h : p ≠ q) :
    Disjoint (shift p) (shift q) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  change (p : ℝ) + x ∈ chosen at hx
  change (q : ℝ) + x ∈ chosen at hy
  have ho : orbit ((p : ℝ) + x) = orbit ((q : ℝ) + x) :=
    (orbit_eq (x := x) (q := p) rfl).trans
      (orbit_eq (x := x) (q := q) rfl).symm
  have he : (p : ℝ) + x = (q : ℝ) + x :=
    hx.2.symm.trans ((congrArg pick ho).trans hy.2)
  have he' : (p : ℝ) = (q : ℝ) := add_right_cancel he
  apply h
  exact_mod_cast he'

private lemma shift_volume (q : ℚ) : volume (shift q) = volume chosen := by
  unfold shift
  apply measure_preimage_add

private lemma chosen_nonmeasurable : ¬ MeasurableSet chosen := by
  intro hm
  have hn : volume chosen ≠ 0 := by
    intro hz
    have hle : volume (Set.Icc (0 : ℝ) 1) ≤ ∑' q : ℚ, volume (shift q) :=
      (measure_mono cover).trans (measure_iUnion_le shift)
    simp only [shift_volume, hz, tsum_zero, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one] at hle
    exact (not_le_of_gt zero_lt_one) hle
  let q : ℕ → ℚ := fun n => 1 / ((n : ℚ) + 1)
  have hq : Function.Injective q := by
    intro i j hij
    have he : (i : ℚ) + 1 = (j : ℚ) + 1 := by
      simpa only [q, one_div, inv_inj] using hij
    have he' : (i : ℚ) = (j : ℚ) := add_right_cancel he
    exact_mod_cast he'
  have hq_bounds : ∀ n : ℕ, (q n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    dsimp [q]
    push_cast
    constructor
    · positivity
    · have h : (1 : ℝ) ≤ (n : ℝ) + 1 :=
        le_add_of_nonneg_left (Nat.cast_nonneg n)
      simpa only [div_one, one_div_one] using
        (one_div_le_one_div_of_le zero_lt_one h)
  let A : ℕ → Set ℝ := fun n => shift (q n)
  have hA : ∀ n, MeasurableSet (A n) := by
    intro n
    exact hm.preimage (measurable_const.add measurable_id)
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    exact shifts_disjoint (fun e => hij (hq e))
  have hb : (⋃ n, A n) ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    obtain ⟨n, h⟩ := Set.mem_iUnion.mp hx
    change (q n : ℝ) + x ∈ chosen at h
    obtain ⟨hl, hu⟩ := h.1
    obtain ⟨hql, hqu⟩ := hq_bounds n
    constructor <;> linarith
  have hf : volume (⋃ n, A n) < ∞ := by
    apply lt_of_le_of_lt (measure_mono hb)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hd' : Pairwise (fun i j : ℕ => Disjoint (A (i + 1)) (A (j + 1))) := by
    intro i j hij
    exact hd (fun e => hij (Nat.succ.inj e))
  have hm' : ∀ n : ℕ, MeasurableSet (A (n + 1)) := fun n => hA (n + 1)
  have heq : volume (⋃ n : ℕ, A (n + 1)) = volume (⋃ n, A n) := by
    rw [measure_iUnion hd' hm', measure_iUnion hd hA]
    exact tsum_congr fun n =>
      (shift_volume (q (n + 1))).trans (shift_volume (q n)).symm
  have hu : A 0 ∪ (⋃ n : ℕ, A (n + 1)) = ⋃ n, A n := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hx | ⟨n, hx⟩)
      · exact ⟨0, hx⟩
      · exact ⟨n + 1, hx⟩
    · rintro ⟨n, hx⟩
      cases n with
      | zero => exact Or.inl hx
      | succ n => exact Or.inr ⟨n, hx⟩
  have hd0 : Disjoint (A 0) (⋃ n : ℕ, A (n + 1)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨n, hn'⟩ := Set.mem_iUnion.mp hy
    have hne : (0 : ℕ) ≠ n + 1 := (Nat.succ_ne_zero n).symm
    exact Set.disjoint_left.mp (hd hne) hx hn'
  have ha := measure_union hd0.symm (hA 0) (μ := volume)
  rw [Set.union_comm, hu, heq] at ha
  have hf0 : volume (A 0) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_iUnion A 0)) hf)
  have hn0 : volume (A 0) ≠ 0 := by
    change volume (shift (q 0)) ≠ 0
    rw [shift_volume]
    exact hn
  have hp := ENNReal.toReal_pos hn0 hf0
  have har := congrArg ENNReal.toReal ha
  rw [ENNReal.toReal_add hf.ne hf0] at har
  linarith

private abbrev par : Parameter := ⟨2, 1, Unit, ⊤⟩

private def idle : Process par := fun _ _ _ => 0

private def policy : Process par :=
  fun t _ i =>
    if (t : ℝ) ∈ chosen then
      if i = (0 : Fin 2) then 1 else 0
    else
      if i = (0 : Fin 2) then 0 else 1

private lemma policy_nonmeasurable : ¬ Measurable (Function.uncurry policy) := by
  intro hm
  let τ : ℝ → ℝ≥0 := fun r => ⟨max r 0, le_max_right _ _⟩
  have hτ : Continuous τ := by
    change Continuous (fun r : ℝ => (⟨max r 0, le_max_right _ _⟩ : ℝ≥0))
    apply Continuous.subtype_mk
    exact continuous_id.max continuous_const
  have hp : Measurable (fun r : ℝ => (τ r, (() : par.Outcome))) :=
    hτ.measurable.prod_mk measurable_const
  have hv : Measurable (fun v : V par => v (0 : Fin 2)) :=
    measurable_pi_apply _
  have hc : Measurable (fun r : ℝ => policy (τ r) () (0 : Fin 2)) :=
    hv.comp (hm.comp hp)
  have he : chosen = Set.Icc (0 : ℝ) 1 ∩
      (fun r : ℝ => policy (τ r) () (0 : Fin 2)) ⁻¹' ({1} : Set ℝ) := by
    ext r
    change r ∈ chosen ↔ r ∈ Set.Icc (0 : ℝ) 1 ∧ policy (τ r) () (0 : Fin 2) = 1
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      have hr : (τ r : ℝ) = r := max_eq_left h.1.1
      simp only [policy, hr, if_pos h, if_pos rfl, if_true]
    · rintro ⟨hr, heq⟩
      have hτr : (τ r : ℝ) = r := max_eq_left hr.1
      by_contra hn
      simp only [policy, hτr, if_neg hn, if_pos rfl, if_true] at heq
      exact zero_ne_one heq
  apply chosen_nonmeasurable
  rw [he]
  exact measurableSet_Icc.inter (hc (measurableSet_singleton 1))

private lemma all_sets (s : Set par.Outcome) : s = ∅ ∨ s = Set.univ := by
  by_cases h : () ∈ s
  · right
    apply Set.eq_univ_of_forall
    intro x
    cases x
    exact h
  · left
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x
    cases x
    exact h

private lemma unit_measurable_set (s : Set par.Outcome) : MeasurableSet s := by
  rcases all_sets s with rfl | rfl
  · exact MeasurableSet.empty
  · exact MeasurableSet.univ

private lemma unit_measurable {β : Type} [MeasurableSpace β] (f : par.Outcome → β) :
    Measurable f :=
  fun _ _ => unit_measurable_set _

-- One mode, zero noise, and equal service and abandonment rates give drift −x.
private def dat : Input par where
  law := Measure.dirac (() : par.Outcome)
  noise := idle
  initial := fun _ => 0
  pi := fun _ => 1
  gen := fun _ _ => 0
  inverse := fun _ _ => 1
  arr := fun _ _ => 1 / 2
  srv := fun _ _ => 1
  abd := fun _ _ => 1
  hatArr := fun _ _ => 0
  hatSrv := fun _ _ => 0
  arrN := fun n _ _ => ((n : ℝ) + 1) * (1 / 2)
  srvN := fun _ _ _ => 1
  abdN := fun _ _ _ => 1
  alpha := 1 / 2
  charge := 1
  power := 1

private lemma coeff_ok : coefficients dat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    norm_num [dat, K, par, Fin.sum_univ_one]
  · norm_num [dat, K, par, Fin.sum_univ_one]
  · intro k l
    have hkl : k = l := Subsingleton.elim _ _
    subst l
    refine ⟨fun _ => le_rfl, Relation.ReflTransGen.refl, ?_, ?_⟩ <;>
      norm_num [dat, K, par, Fin.sum_univ_one]
  · norm_num [BrownianQueue.load, avg, dat, I, K, par,
      Fin.sum_univ_two, Fin.sum_univ_one]
  · norm_num [dat]
  · intro i k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [dat]
    · norm_num [dat]
    · norm_num [dat]
    · intro n
      refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ ((n : ℝ) + 1) * (1 / 2)
        positivity
      · exact zero_lt_one
      · exact zero_lt_one
    · have he : ∀ n : ℕ, ((n : ℝ) + 1) * (1 / 2) / ((n : ℝ) + 1) = 1 / 2 := by
        intro n
        exact (div_eq_iff (by positivity)).mpr (mul_comm _ _)
      simp only [dat, he]
      exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · simp only [dat, sub_self, mul_zero]
      exact tendsto_const_nhds
    · simp only [dat, sub_self, mul_zero]
      exact tendsto_const_nhds

private lemma inverse_diff (k l : K par) : dat.inverse k l - dat.pi l = 0 :=
  sub_self 1

private lemma noise_zero (t : ℝ≥0) (w : par.Outcome) (i : I par) :
    dat.noise t w i = 0 := rfl

private lemma covariance_zero (i j : I par) : BrownianQueue.cov dat i j = 0 := by
  have h₁ : ¬ 1 ≤ dat.alpha := by norm_num [dat]
  have h₂ : dat.alpha ≤ 1 := by norm_num [dat]
  simp only [BrownianQueue.cov, theta, h₁, h₂, false_and, if_false, if_true,
    inverse_diff, mul_zero, Finset.sum_const_zero, add_zero]

private lemma brownian_ok : brownian dat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dat]
  · exact fun e _ => unit_measurable_set e
  · exact fun t => unit_measurable _
  · exact ae_of_all dat.law (fun w => ⟨rfl, continuous_const⟩)
  · intro i j
    rw [covariance_zero, covariance_zero]
  · intro a
    simp only [covariance_zero, mul_zero, zero_mul, Finset.sum_const_zero, le_refl]
  · intro s t hst e he v hv
    rcases all_sets e with rfl | rfl
    · simp
    · simp [dat]
  · intro s t hst a
    simp only [noise_zero, sub_self, covariance_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, Real.toNNReal_zero]
    simp [dat, gaussianReal, Measure.map_dirac, measurable_const]

private lemma accepted : (WholeReference.model par).accepts dat := by
  refine ⟨?_, ?_, ?_, ?_, coeff_ok, brownian_ok⟩
  · exact Nat.zero_lt_succ 1
  · exact Nat.zero_lt_succ 0
  · exact zero_lt_one
  · exact le_rfl

private def window (f : ℝ → ℝ) (t r : ℝ) : ℝ :=
  if r ≥ 0 ∧ r ≤ t then -f r else 0

private lemma solution_nonpos (f : ℝ → ℝ) (hc : Continuous f) (h0 : f 0 = 0)
    (hi : ∀ t : ℝ, 0 < t → Integrable (window f t) volume)
    (he : ∀ t : ℝ, 0 ≤ t → f t = ∫ r, window f t r)
    (t : ℝ) (ht : 0 ≤ t) : f t ≤ 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · exact h0.le
  let S := Set.Icc (0 : ℝ) t ∩ {r | f r ≤ 0}
  have hS : IsCompact S := by
    have hclosed : IsClosed {r : ℝ | f r ≤ 0} :=
      isClosed_le hc continuous_const
    exact (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) t)).of_isClosed_subset
      (isClosed_Icc.inter hclosed) (Set.inter_subset_left _ _)
  have hne : S.Nonempty := ⟨0, ⟨le_rfl, ht'.le⟩, h0.le⟩
  obtain ⟨s, hs, hmax⟩ := hS.exists_isMaxOn hne continuous_id.continuousOn
  have hs0 : 0 ≤ s := hs.1.1
  have hst : s ≤ t := hs.1.2
  have his : Integrable (window f s) volume := by
    rcases eq_or_lt_of_le hs0 with h | h
    · have hz : window f s = fun _ => 0 := by
        funext r
        unfold window
        split
        · rename_i hr
          have hr0 : r = 0 := le_antisymm (hr.2.trans h.ge) hr.1
          rw [hr0, h0, neg_zero]
        · rfl
      simp [hz]
    · exact hi s h
  have hm : window f t ≤ window f s := by
    intro r
    unfold window
    by_cases hr : r ≥ 0 ∧ r ≤ s
    · have hrt : r ≥ 0 ∧ r ≤ t := ⟨hr.1, hr.2.trans hst⟩
      simp only [if_pos hr, if_pos hrt, le_refl]
    · rw [if_neg hr]
      split
      · rename_i hrt
        have hfr : 0 < f r := by
          apply lt_of_not_ge
          intro hle
          have hrS : r ∈ S := ⟨hrt, hle⟩
          have hrs : r ≤ s := hmax hrS
          exact hr ⟨hrt.1, hrs⟩
        exact neg_nonpos.mpr hfr.le
      · exact le_rfl
  calc
    f t = ∫ r, window f t r := he t ht'.le
    _ ≤ ∫ r, window f s r := integral_mono (hi t ht') his hm
    _ = f s := (he s hs0).symm
    _ ≤ 0 := hs.2

private lemma solution_zero (f : ℝ → ℝ) (hc : Continuous f) (h0 : f 0 = 0)
    (hi : ∀ t : ℝ, 0 < t → Integrable (window f t) volume)
    (he : ∀ t : ℝ, 0 ≤ t → f t = ∫ r, window f t r)
    (t : ℝ) (ht : 0 ≤ t) : f t = 0 := by
  have hw : ∀ s : ℝ, window (fun r => -f r) s = fun r => -window f s r := by
    intro s
    funext r
    unfold window
    split <;> simp
  refine le_antisymm (solution_nonpos f hc h0 hi he t ht) (neg_nonpos.mp ?_)
  refine solution_nonpos (fun r => -f r) hc.neg (by simp [h0]) ?_ ?_ t ht
  · intro s hs
    rw [hw s]
    exact (hi s hs).neg
  · intro s hs
    rw [hw s, integral_neg]
    exact congrArg Neg.neg (he s hs)

private def candidateDrift (y : Process par) (t : ℝ) (w : par.Outcome)
    (i : I par) (r : ℝ) : ℝ :=
  if r ≥ 0 ∧ r ≤ t then
    let z := y r.toNNReal w
    let q := max (∑ j, z j) 0 * policy r.toNNReal w i
    avg dat dat.hatArr i - BrownianQueue.load dat i * avg dat dat.hatSrv i -
      avg dat dat.srv i * (z i - q) - avg dat dat.abd i * q
  else 0

private lemma candidateDrift_eq (y : Process par) (t : ℝ) (w : par.Outcome)
    (i : I par) :
    candidateDrift y t w i = window (fun r : ℝ => y r.toNNReal w i) t := by
  funext r
  unfold candidateDrift window
  by_cases h : r ≥ 0 ∧ r ≤ t
  · rw [if_pos h, if_pos h]
    simp [avg, dat, K, par, Fin.sum_univ_one]
  · rw [if_neg h, if_neg h]

private lemma idle_drift (t : ℝ) (w : par.Outcome) (i : I par) :
    candidateDrift idle t w i = fun _ => 0 := by
  rw [candidateDrift_eq]
  funext r
  simp [window, idle]

private lemma null_empty (e : Set par.Outcome)
    (h : (∫ w, if w ∈ e then (1 : ℝ) else 0 ∂dat.law) = 0) : e = ∅ := by
  rcases all_sets e with he | he
  · exact he
  · subst e
    simp [dat, integral_const] at h

private lemma submitted_feasible : (submitted par).feasible dat (policy, idle) := by
  have hgt : ¬ dat.alpha > 1 := by norm_num [dat]
  have hne : ¬ dat.alpha = 1 := by norm_num [dat]
  repeat' apply And.intro
  · exact coeff_ok.2.2.2.1
  · intro i j
    simp only [hgt, hne, if_false, inverse_diff, mul_zero, zero_mul,
      Finset.sum_const_zero]
  · intro a
    simp only [hgt, hne, if_false, inverse_diff, mul_zero, zero_mul,
      Finset.sum_const_zero, ge_iff_le, le_refl]
  · intro t ht i
    exact unit_measurable _
  · intro t ht w
    change (∀ i : Fin 2, 0 ≤ policy t.toNNReal w i) ∧
      (∑ i : Fin 2, policy t.toNNReal w i) = 1
    constructor
    · intro i
      unfold policy
      split <;> split <;> norm_num
    · rw [Fin.sum_univ_two]
      by_cases h : max t 0 ∈ chosen <;> simp [policy, h]
  · intro t ht e he
    refine ⟨unit_measurable_set _, ?_⟩
    intro hn a ha
    have he0 : e = ∅ := null_empty e hn.2
    have ha0 : a = ∅ := Set.eq_empty_of_subset_empty (he0 ▸ ha)
    have hae : a = e := ha0.trans he0.symm
    refine ⟨unit_measurable_set _, ?_⟩
    intro M hM
    rw [hae]
    exact he M hM
  · intro s t hst e he a
    constructor
    · simp only [hgt, hne, if_false, inverse_diff, noise_zero, sub_self,
        mul_zero, zero_mul, Finset.sum_const_zero, Real.cos_zero,
        zero_div, neg_zero, Real.exp_zero, mul_one]
    · simp only [noise_zero, sub_self, mul_zero, Finset.sum_const_zero,
        Real.sin_zero, ite_self, integral_zero]
  · intro t ht i
    exact unit_measurable _
  · intro t ht i c M hM
    exact hM.2.1 t ⟨ht, le_rfl⟩ i c
  · refine ⟨∅, ⟨MeasurableSet.empty, ?_⟩, ?_⟩
    · simp
    · intro w hw
      refine ⟨?_, rfl, ?_, ?_⟩
      · intro i
        exact continuous_const
      · intro t ht i
        change Integrable (candidateDrift idle t w i) volume
        simp [idle_drift]
      · intro t ht i
        change (0 : ℝ) = 0 + (∫ r, candidateDrift idle t w i r) + 0
        simp [idle_drift]
  · intro y hy
    obtain ⟨N, hN, hpath⟩ := hy.2.2
    refine ⟨N, hN, ?_⟩
    intro w hw t ht
    obtain ⟨hc, hinit, hi, he⟩ := hpath w hw
    funext i
    change y t.toNNReal w i = 0
    refine solution_zero (fun r : ℝ => y r.toNNReal w i)
      (hc i) (congrFun hinit i) ?_ ?_ t ht
    · intro s hs
      have h : Integrable (candidateDrift y s w i) volume := hi s hs i
      rw [candidateDrift_eq] at h
      exact h
    · intro s hs
      have h : y s.toNNReal w i =
          (0 : ℝ) + (∫ r, candidateDrift y s w i r) + 0 := he s hs i
      rw [zero_add, add_zero, candidateDrift_eq] at h
      exact h
  · intro t ht
    constructor
    · refine ⟨∅, ⟨MeasurableSet.empty, ?_⟩, ?_⟩
      · simp
      · intro w hw
        have hz : Real.rpow 0 1 = 0 := Real.zero_rpow one_ne_zero
        simp [idle, dat, hz]
    · exact unit_measurable _

private lemma impossible_lift (a : Decision par) (ha : dynamics dat a)
    (ho : a.u = policy) : False := by
  have hm : Measurable (Function.uncurry a.u) := ha.2.1
  rw [ho] at hm
  exact policy_nonmeasurable hm

private theorem failure :
    ¬ PlanGraph.Equivalent (WholeReference.model par) (submitted par) := by
  refine PlanGraph.candOnly (a := WholeReference.model par) (b := submitted par)
    dat (policy, idle) accepted submitted_feasible ?_
  rintro ⟨a, ha, ho, hv⟩
  exact impossible_lift a ha ho

end QueueWitness

end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  exact QueueWitness.failure (h QueueWitness.par)

#print axioms verified
