import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- TYPE: necessary
-- IDS: fix_instance, segment_range, origin_dest, successor_unique, deadline_def,
-- nominal_total, cumulative_nominal, success_iff_nominal, policy_set, objective
-- CLAIM: 取截止时间 5/2，两站两线，首线候车及车程均匀分布于 [1,49/48]，
-- 第二线均为 [2,97/48]。参考模型接受该输入，所给历史策略可行且成功概率为 1。
-- 原稿每个实例至少六段，每段至少两分钟，因此相同截止时间下任何策略的
-- 成功概率及其上确界均为 0。满足下述原稿必要片段的任何模型均不图等价。
-- LINK: 见证属于公开的一般连续网络输入域，且确实满足参考模型 dataOK，
-- 不属于原稿另外限定的十个分层实例域。这里证明的是参考模型要求的全域
-- 图比较，不能据此断言限定在十个实例上的离散递推错误。片段保留隐藏实例、
-- 策略集合、逐策略概率、样本空间、到达事件和实际路径，不以拒收输入代替证明。

open MeasureTheory TransitContinuous
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 4000000

abbrev p503Par : WholeReference.Parameter := ⟨ℕ, Bool⟩

def p503Base : Bool → ℝ
  | false => 1
  | true => 2

def p503Box (b : ℝ) : ℝ → ℝ :=
  (Set.Icc b (b + 1 / 48)).indicator (fun _ => (48 : ℝ))

def p503CDF (b t : ℝ) : ℝ :=
  ∫ x in Set.Icc (0 : ℝ) t, p503Box b x

theorem p503IntegralEq {t : ℝ} {f g : ℝ → ℝ}
    (he : ∀ x ∈ Set.Icc (0 : ℝ) t, f x = g x) :
    (∫ x in Set.Icc (0 : ℝ) t, f x) =
      ∫ x in Set.Icc (0 : ℝ) t, g x := by
  have hm : ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) t),
      x ∈ Set.Icc (0 : ℝ) t :=
    ae_restrict_mem measurableSet_Icc
  exact integral_congr_ae (hm.mono he)

theorem p503IntTransfer {t : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) t))
    (he : ∀ x ∈ Set.Icc (0 : ℝ) t, f x = g x) :
    IntegrableOn g (Set.Icc (0 : ℝ) t) := by
  have hm : ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) t),
      x ∈ Set.Icc (0 : ℝ) t :=
    ae_restrict_mem measurableSet_Icc
  exact Integrable.congr hf (hm.mono he)

theorem p503BoxInt (b : ℝ) : Integrable (p503Box b) := by
  have hc : Continuous (fun _ : ℝ => (48 : ℝ)) := continuous_const
  have hi : IntegrableOn (fun _ : ℝ => (48 : ℝ))
      (Set.Icc b (b + 1 / 48)) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  exact (integrable_indicator_iff measurableSet_Icc).2 hi

theorem p503Mass (b : ℝ) (s : Set ℝ)
    (hs : Set.Icc b (b + 1 / 48) ⊆ s) :
    (∫ x in s, p503Box b x) = 1 := by
  unfold p503Box
  rw [integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_self_of_subset_left hs, setIntegral_const,
    Real.volume_Icc,
    ENNReal.toReal_ofReal (show 0 ≤ b + (1 : ℝ) / 48 - b by linarith),
    smul_eq_mul]
  ring

theorem p503CDFFormula (b t : ℝ) :
    p503CDF b t = max (min (b + 1 / 48) t - max b 0) 0 * 48 := by
  have he : ∀ x : ℝ, (ENNReal.ofReal x).toReal = max x 0 := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [ENNReal.toReal_ofReal hx, max_eq_left hx]
    · have hx' : x ≤ 0 := le_of_not_ge hx
      simp [ENNReal.ofReal_of_nonpos hx', max_eq_right hx']
  have hi : Set.Icc b (b + 1 / 48) ∩ Set.Icc (0 : ℝ) t =
      Set.Icc (max b 0) (min (b + 1 / 48) t) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, max_le_iff, le_min_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩
  unfold p503CDF p503Box
  rw [integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, hi,
    setIntegral_const, Real.volume_Icc, he, smul_eq_mul]

theorem p503CDFCont (b : ℝ) : Continuous (p503CDF b) := by
  have he : p503CDF b =
      fun t : ℝ => max (min (b + 1 / 48) t - max b 0) 0 * 48 :=
    funext (p503CDFFormula b)
  rw [he]
  exact (((continuous_const.min continuous_id).sub continuous_const).max
    continuous_const).mul continuous_const

theorem p503CDFZero (b t : ℝ) (ht : t ≤ b) :
    p503CDF b t = 0 := by
  have h : min (b + 1 / 48) t - max b 0 ≤ 0 :=
    sub_nonpos.mpr ((min_le_right _ _).trans (ht.trans (le_max_left _ _)))
  rw [p503CDFFormula, max_eq_right h, zero_mul]

theorem p503CDFOne (b t : ℝ) (hb : 0 ≤ b) (ht : b + 1 / 48 ≤ t) :
    p503CDF b t = 1 := by
  apply p503Mass
  intro x hx
  exact ⟨hb.trans hx.1, hx.2.trans ht⟩

theorem p503Density (b : ℝ) (hb : 0 ≤ b) : isDensity (p503Box b) := by
  refine ⟨?_, (p503BoxInt b).integrableOn, ?_⟩
  · intro x _
    by_cases hx : x ∈ Set.Icc b (b + 1 / 48)
    · rw [p503Box, Set.indicator_of_mem hx]
      norm_num
    · rw [p503Box, Set.indicator_of_not_mem hx]
  · apply p503Mass
    intro x hx
    exact hb.trans hx.1

def p503Start : Station ℕ Bool := ⟨0, {false, true}⟩

def p503End : Station ℕ Bool := ⟨1, {false, true}⟩

def p503Exit (i : Bool) : Arrival ℕ Bool := ⟨p503End, i⟩

def p503Act (a : Arrival ℕ Bool) : Act :=
  if a.station.site = 0 then .board else .alight

def p503Allowed (a : Arrival ℕ Bool) : Prop :=
  a.station.site = 0 ∨ a.station = p503End

def p503Data : TransitContinuous.Input ℕ Bool where
  origin := p503Start
  destination := p503End
  deadline := 5 / 2
  waitDensity := fun _ i => p503Box (p503Base i)
  rideDensity := fun _ i => p503Box (p503Base i)
  successor := fun _ i => p503Exit i
  available := fun a b => p503Allowed a ∧ b = p503Act a

def p503Pol : Policy ℕ Bool := fun _ o => p503Act o.atArrival

def p503Plan : WholeReference.Plan p503Par := ⟨p503Pol⟩

theorem p503DataOK : dataOK p503Data := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) ≤ 5 / 2
    norm_num
  · exact ⟨false, by simp [p503Data, p503Start]⟩
  · exact ⟨false, by simp [p503Data, p503End]⟩
  · intro _ i
    have hb : 0 ≤ p503Base i := by
      cases i <;> norm_num [p503Base]
    exact ⟨p503Density _ hb, p503Density _ hb⟩

theorem p503Links : respectsLinks p503Data p503Pol := by
  intro _ o h
  obtain ⟨_, ha⟩ := h
  exact ⟨ha.1, rfl⟩

theorem p503AtEnd (n : ℕ) (past : History ℕ Bool) (t r : ℝ)
    (ht : 0 ≤ t) :
    withinSteps p503Data p503Pol n past (.station p503End) t r = 1 := by
  have hh : hit p503Data (.station p503End) t := ⟨ht, rfl⟩
  cases n <;> rw [withinSteps, if_pos hh]

theorem p503Step (n : ℕ) (past : History ℕ Bool) (a : Arrival ℕ Bool)
    (t r : ℝ) (ht : 0 ≤ t) (ha : p503Allowed a) :
    withinSteps p503Data p503Pol (n + 1) past (.arrival a) t r =
      withinSteps p503Data p503Pol n
        (past ++ [(⟨a, t, r⟩, p503Act a)])
        (afterChoice a r (p503Act a)).1 t
        (afterChoice a r (p503Act a)).2 := by
  rw [withinSteps]
  simp [hit, p503Data, p503Pol, ha, not_lt.mpr ht]

theorem p503Off (n : ℕ) (past : History ℕ Bool) (i : Bool)
    (t r : ℝ) (ht : 0 ≤ t) :
    withinSteps p503Data p503Pol n past (.arrival (p503Exit i)) t r =
      if n = 0 then 0 else 1 := by
  cases n with
  | zero =>
    rw [withinSteps]
    simp [hit]
  | succ n =>
    rw [p503Step n past (p503Exit i) t r ht (Or.inr rfl)]
    have ha : p503Act (p503Exit i) = .alight := by
      simp [p503Act, p503Exit, p503End]
    rw [ha, if_neg (Nat.succ_ne_zero n)]
    exact p503AtEnd n _ t r ht

theorem p503Ride (n : ℕ) (past : History ℕ Bool) (y : ℕ) (i : Bool)
    (t : ℝ) (ht : 0 ≤ t) :
    withinSteps p503Data p503Pol n past (.ride y i) t 0 =
      if 2 ≤ n then p503CDF (p503Base i) t else 0 := by
  cases n with
  | zero =>
    rw [withinSteps]
    simp [hit]
  | succ n =>
    have hn : ¬ hit p503Data (.ride y i) t := by simp [hit]
    rw [withinSteps, if_neg hn, if_neg (not_lt.mpr ht)]
    change (∫ x in Set.Icc (0 : ℝ) t, p503Box (p503Base i) x *
      withinSteps p503Data p503Pol n past (.arrival (p503Exit i)) (t - x) 0) = _
    have he :
        (∫ x in Set.Icc (0 : ℝ) t, p503Box (p503Base i) x *
          withinSteps p503Data p503Pol n past
            (.arrival (p503Exit i)) (t - x) 0) =
        ∫ x in Set.Icc (0 : ℝ) t, p503Box (p503Base i) x *
          (if n = 0 then (0 : ℝ) else 1) := by
      apply p503IntegralEq
      intro x hx
      rw [p503Off n past i (t - x) 0 (sub_nonneg.mpr hx.2)]
    rw [he]
    cases n with
    | zero => simp
    | succ n =>
      have h2 : 2 ≤ n.succ.succ := by omega
      simp [h2, p503CDF]

theorem p503NotEnd (s : Station ℕ Bool) (i : Bool) :
    (arriving s i).station ≠ p503End := by
  intro he
  have hm : i ∈ (arriving s i).station.pending := by
    rw [he]
    cases i <;> simp [p503End]
  simp [arriving, Finset.mem_erase] at hm

theorem p503AtArrival (n : ℕ) (past : History ℕ Bool)
    (s : Station ℕ Bool) (i : Bool) (t r : ℝ) (ht : 0 ≤ t) :
    withinSteps p503Data p503Pol n past (.arrival (arriving s i)) t r =
      if s.site = 0 ∧ 3 ≤ n then p503CDF (p503Base i) t else 0 := by
  cases n with
  | zero =>
    rw [withinSteps]
    simp [hit]
  | succ n =>
    by_cases hs : s.site = 0
    · have ha : p503Allowed (arriving s i) := Or.inl hs
      rw [p503Step n past (arriving s i) t r ht ha]
      have hb : p503Act (arriving s i) = .board := by
        simp [p503Act, arriving, hs]
      have hi : (s.site = 0 ∧ 3 ≤ n + 1) ↔ 2 ≤ n := by omega
      rw [hb]
      have hride := p503Ride n
        (past ++ [(⟨arriving s i, t, r⟩, Act.board)]) s.site i t ht
      by_cases htwo : 2 ≤ n
      · rw [if_pos (hi.mpr htwo)]
        rw [if_pos htwo] at hride
        exact hride
      · rw [if_neg (mt hi.mp htwo)]
        rw [if_neg htwo] at hride
        exact hride
    · have ha : ¬ p503Allowed (arriving s i) := by
        intro h
        exact h.elim hs (p503NotEnd s i)
      rw [withinSteps]
      simp [hit, p503Data, p503Pol, ha, not_lt.mpr ht, hs]

def p503Weight (s : Station ℕ Bool) (i : Bool) (r h : ℝ) : ℝ :=
  (1 - p503CDF (p503Base i) r)⁻¹ *
    ∏ j ∈ (arriving s i).station.pending,
      (1 - p503CDF (p503Base j) (r + h)) /
        (1 - p503CDF (p503Base j) r)

theorem p503First (s : Station ℕ Bool) (i : Bool) (r h : ℝ) :
    firstDensity p503Data s i r h =
      p503Box (p503Base i) (r + h) * p503Weight s i r h := by
  simp only [firstDensity, p503Data, survive, p503CDF, p503Weight,
    arriving, div_eq_mul_inv, mul_assoc]

theorem p503WeightCont (s : Station ℕ Bool) (i : Bool) (r : ℝ) :
    Continuous (p503Weight s i r) := by
  have hc (j : Bool) :
      Continuous (fun h : ℝ =>
        (1 - p503CDF (p503Base j) (r + h)) /
          (1 - p503CDF (p503Base j) r)) := by
    have ht : Continuous (fun h : ℝ => r + h) :=
      continuous_const.add continuous_id
    have hu : Continuous (fun h : ℝ => p503CDF (p503Base j) (r + h)) :=
      (p503CDFCont (p503Base j)).comp ht
    simp only [div_eq_mul_inv]
    exact (continuous_const.sub hu).mul continuous_const
  have hp (m : Finset Bool) :
      Continuous (fun h : ℝ => ∏ j ∈ m,
        (1 - p503CDF (p503Base j) (r + h)) /
          (1 - p503CDF (p503Base j) r)) := by
    induction m using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert j m hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hc j).mul ih
  exact continuous_const.mul (hp (arriving s i).station.pending)

theorem p503WeightedInt (b r t : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    IntegrableOn (fun x => p503Box b (r + x) * g x) (Set.Icc (0 : ℝ) t) := by
  let B : Set ℝ := (fun x : ℝ => r + x) ⁻¹' Set.Icc b (b + 1 / 48)
  have ht : Continuous (fun x : ℝ => r + x) :=
    continuous_const.add continuous_id
  have hm : MeasurableSet B := ht.measurable measurableSet_Icc
  have he : (fun x : ℝ => p503Box b (r + x) * g x) =
      B.indicator (fun x => (48 : ℝ) * g x) := by
    funext x
    by_cases hx : r + x ∈ Set.Icc b (b + 1 / 48)
    · rw [Set.indicator_of_mem (show x ∈ B from hx)]
      rw [p503Box, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_not_mem (show x ∉ B from hx)]
      rw [p503Box, Set.indicator_of_not_mem hx, zero_mul]
  rw [he]
  have hc : Continuous (fun x => (48 : ℝ) * g x) :=
    continuous_const.mul hg
  have hi : IntegrableOn (fun x => (48 : ℝ) * g x) (Set.Icc (0 : ℝ) t) :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  exact Integrable.indicator hi hm

theorem p503WaitingInt (n : ℕ) (past : History ℕ Bool)
    (s : Station ℕ Bool) (i : Bool) (t r : ℝ) :
    IntegrableOn (fun x => firstDensity p503Data s i r x *
      withinSteps p503Data p503Pol n past
        (.arrival (arriving s i)) (t - x) (r + x))
      (Set.Icc (0 : ℝ) t) := by
  let g : ℝ → ℝ := fun x =>
    if s.site = 0 ∧ 3 ≤ n then p503CDF (p503Base i) (t - x) else 0
  have hg : Continuous g := by
    have ht : Continuous (fun x : ℝ => t - x) :=
      continuous_const.sub continuous_id
    by_cases h : s.site = 0 ∧ 3 ≤ n
    · simp only [g, if_pos h]
      exact (p503CDFCont (p503Base i)).comp ht
    · simp only [g, if_neg h]
      exact continuous_const
  have hi := p503WeightedInt (p503Base i) r t
    (fun x => p503Weight s i r x * g x) ((p503WeightCont s i r).mul hg)
  refine p503IntTransfer hi ?_
  intro x hx
  change p503Box (p503Base i) (r + x) * (p503Weight s i r x * g x) =
    firstDensity p503Data s i r x *
      withinSteps p503Data p503Pol n past
        (.arrival (arriving s i)) (t - x) (r + x)
  rw [p503First s i r x,
    p503AtArrival n past s i (t - x) (r + x) (sub_nonneg.mpr hx.2),
    mul_assoc]

theorem p503RidingInt (n : ℕ) (past : History ℕ Bool)
    (i : Bool) (t : ℝ) :
    IntegrableOn (fun x => p503Box (p503Base i) x *
      withinSteps p503Data p503Pol n past
        (.arrival (p503Exit i)) (t - x) 0)
      (Set.Icc (0 : ℝ) t) := by
  let c : ℝ := if n = 0 then 0 else 1
  have hi := p503WeightedInt (p503Base i) 0 t
    (fun _ : ℝ => c) continuous_const
  refine p503IntTransfer hi ?_
  intro x hx
  change p503Box (p503Base i) (0 + x) * c =
    p503Box (p503Base i) x *
      withinSteps p503Data p503Pol n past
        (.arrival (p503Exit i)) (t - x) 0
  rw [zero_add, p503Off n past i (t - x) 0 (sub_nonneg.mpr hx.2)]

theorem p503Integrals : integralsOK p503Data p503Pol := by
  intro n past t r _ _ _
  constructor
  · intro s _ i _
    exact p503WaitingInt n past s i t r
  · intro _ i
    exact p503RidingInt n past i t

theorem p503Pending : pendingOK p503Data p503Start 0 := by
  intro i _
  change 0 < 1 - p503CDF (p503Base i) 0
  have hb : 0 ≤ p503Base i := by
    cases i <;> norm_num [p503Base]
  rw [p503CDFZero _ _ hb]
  norm_num

theorem p503WeightOne (h : ℝ) (hh : h ≤ 2) :
    p503Weight p503Start false 0 h = 1 := by
  have he : (arriving p503Start false).station.pending = {true} := by
    ext j
    cases j <;> simp [arriving, p503Start, Finset.mem_erase]
  unfold p503Weight
  rw [he, Finset.prod_singleton, zero_add]
  change (1 - p503CDF 1 0)⁻¹ *
    ((1 - p503CDF 2 h) / (1 - p503CDF 2 0)) = 1
  rw [p503CDFZero 1 0 (by norm_num), p503CDFZero 2 h hh,
    p503CDFZero 2 0 (by norm_num)]
  norm_num

theorem p503RootTerm (n : ℕ) (i : Bool) :
    (∫ h in Set.Icc (0 : ℝ) (5 / 2),
      firstDensity p503Data p503Start i 0 h *
        withinSteps p503Data p503Pol n [] (.arrival (arriving p503Start i))
          (5 / 2 - h) (0 + h)) =
      if i = false ∧ 3 ≤ n then 1 else 0 := by
  have he :
      (∫ h in Set.Icc (0 : ℝ) (5 / 2),
        firstDensity p503Data p503Start i 0 h *
          withinSteps p503Data p503Pol n [] (.arrival (arriving p503Start i))
            (5 / 2 - h) (0 + h)) =
      ∫ h in Set.Icc (0 : ℝ) (5 / 2),
        if i = false ∧ 3 ≤ n then p503Box 1 h else 0 := by
    apply p503IntegralEq
    intro h hh
    rw [p503First p503Start i 0 h,
      p503AtArrival n [] p503Start i (5 / 2 - h) (0 + h)
        (sub_nonneg.mpr hh.2), zero_add]
    have hs : p503Start.site = 0 := rfl
    by_cases hn : 3 ≤ n
    · cases i with
      | false =>
        by_cases hm : h ∈ Set.Icc (1 : ℝ) (1 + 1 / 48)
        · have hu : h ≤ 1 + 1 / 48 := hm.2
          have hw : p503Weight p503Start false 0 h = 1 :=
            p503WeightOne h (by linarith)
          have hc : p503CDF 1 (5 / 2 - h) = 1 :=
            p503CDFOne _ _ (by norm_num) (by linarith)
          simp [p503Base, hs, hn, hw, hc]
        · have hz : p503Box 1 h = 0 := by
            rw [p503Box, Set.indicator_of_not_mem hm]
          simp [p503Base, hs, hn, hz]
      | true =>
        by_cases hm : h ∈ Set.Icc (2 : ℝ) (2 + 1 / 48)
        · have hl : 2 ≤ h := hm.1
          have hc : p503CDF 2 (5 / 2 - h) = 0 :=
            p503CDFZero _ _ (by linarith)
          simp [p503Base, hs, hn, hc]
        · have hz : p503Box 2 h = 0 := by
            rw [p503Box, Set.indicator_of_not_mem hm]
          simp [p503Base, hs, hn, hz]
    · simp [hn]
  rw [he]
  by_cases hb : i = false ∧ 3 ≤ n
  · simp only [if_pos hb]
    apply p503Mass
    intro x hx
    have hl : 1 ≤ x := hx.1
    have hu : x ≤ 1 + 1 / 48 := hx.2
    exact ⟨by linarith, by linarith⟩
  · simp only [if_neg hb, integral_zero]

theorem p503AtRoot (n : ℕ) :
    withinSteps p503Data p503Pol n [] (.station p503Start) (5 / 2) 0 =
      if 4 ≤ n then 1 else 0 := by
  have hn : ¬ hit p503Data (.station p503Start) (5 / 2) := by
    simp [hit, p503Data, p503Start, p503End]
  cases n with
  | zero =>
    rw [withinSteps, if_neg hn]
    norm_num
  | succ n =>
    rw [withinSteps, if_neg hn,
      if_neg (show ¬ (5 / 2 : ℝ) < 0 by norm_num)]
    have hS : p503Start.pending = {false, true} := rfl
    have hF : false ∉ ({true} : Finset Bool) := by simp
    simp only [hS, Finset.sum_insert hF, Finset.sum_singleton, p503RootTerm]
    rw [if_pos p503Pending]
    have he : 4 ≤ n + 1 ↔ 3 ≤ n := by omega
    simp [he]

theorem p503Success : success p503Data p503Pol = 1 := by
  let u : ℕ → ℝ := fun n =>
    withinSteps p503Data p503Pol n [] (.station p503Start) (5 / 2) 0
  change sSup (Set.range u) = 1
  have hb : ∀ x ∈ Set.range u, x ≤ 1 := by
    rintro _ ⟨n, rfl⟩
    change withinSteps p503Data p503Pol n [] (.station p503Start) (5 / 2) 0 ≤ 1
    rw [p503AtRoot]
    split <;> norm_num
  have hm : (1 : ℝ) ∈ Set.range u := by
    refine ⟨4, ?_⟩
    change withinSteps p503Data p503Pol 4 [] (.station p503Start) (5 / 2) 0 = 1
    rw [p503AtRoot, if_pos (le_refl 4)]
  exact le_antisymm (csSup_le (Set.range_nonempty u) hb)
    (le_csSup ⟨1, hb⟩ hm)

-- 原稿路径片段。false、true 分别编码第一、第二线，Fin 4 编码四种情景。
-- 每经过一条线路恰好增加一层。没有把最短总时间作为额外假设。
def p503Duration (a : Bool × Fin 4) : ℕ :=
  if a.1 = true then 4 + a.2.val
  else if a.2.val < 2 then 2 + a.2.val else 7 + a.2.val

def p503Layer : ℕ → List (Bool × Fin 4) → ℕ
  | k, [] => k
  | k, _ :: xs => p503Layer (k + 1) xs

def p503Elapsed : List (Bool × Fin 4) → ℕ
  | [] => 0
  | a :: xs => p503Duration a + p503Elapsed xs

theorem p503DurationLower (a : Bool × Fin 4) :
    2 ≤ p503Duration a := by
  unfold p503Duration
  split
  · omega
  · split <;> omega

theorem p503PathLower (xs : List (Bool × Fin 4)) (k : ℕ) :
    2 * p503Layer k xs ≤ 2 * k + p503Elapsed xs := by
  induction xs generalizing k with
  | nil => simp [p503Layer, p503Elapsed]
  | cons a xs ih =>
    have hd := p503DurationLower a
    have hi := ih (k + 1)
    simp only [p503Layer, p503Elapsed]
    omega

-- 只抽取概率公理中所需的空事件概率，以及原稿对实际到达路径的要求。
-- reached 表示到达终点，onTime 表示首次到达时间不超过预算。
-- 各策略可有不同的隐藏样本空间和概率律。
def p503PathLaw (L D : ℕ) (v : ℝ) : Prop :=
  ∃ (Ω : Type) (Pr : Set Ω → ℝ) (reached onTime : Set Ω)
    (path : Ω → List (Bool × Fin 4)) (e : Ω → ℕ),
    Pr ∅ = 0 ∧
    onTime ⊆ reached ∧
    (∀ ω ∈ reached,
      p503Layer 0 (path ω) = L ∧
      e ω = p503Elapsed (path ω) ∧
      (ω ∈ onTime ↔ e ω ≤ D)) ∧
    v = Pr onTime

theorem p503PathZero (L D : ℕ) (v : ℝ)
    (hL : 6 ≤ L) (hD : D < 12) (hv : p503PathLaw L D v) :
    v = 0 := by
  obtain ⟨Ω, Pr, reached, onTime, path, e, h0, hsub, hpath, he⟩ := hv
  have hempty : onTime = ∅ := by
    apply Set.eq_empty_of_forall_not_mem
    intro ω hω
    obtain ⟨hl, ht, hiff⟩ := hpath ω (hsub hω)
    have hle := hiff.mp hω
    have hmin := p503PathLower (path ω) 0
    omega
  rw [he, hempty, h0]

-- 保留原稿的十个隐藏实例及固定编号。最后的析取同时容纳逐策略目标值
-- 和原稿 objective 所写的策略概率上确界，两种读法均受同一时间下界约束。
def p503FrozenFragment (T : ℝ) (π : WholeReference.Plan p503Par) (v : ℝ) : Prop :=
  ∃ (q : Fin 10) (L D : Fin 10 → ℕ)
    (policies : Set (WholeReference.Plan p503Par))
    (u : WholeReference.Plan p503Par → ℝ),
    (∀ j, 6 ≤ L j ∧ L j ≤ 89) ∧
    0 < T ∧
    2 * T = 2 * (D q : ℝ) + 1 ∧
    π ∈ policies ∧
    (∀ ρ ∈ policies, p503PathLaw (L q) (D q) (u ρ)) ∧
    (v = u π ∨ v = sSup (u '' policies))

theorem p503FrozenZero (T : ℝ) (π : WholeReference.Plan p503Par) (v : ℝ)
    (ht : T < 12) (h : p503FrozenFragment T π v) :
    v = 0 := by
  obtain ⟨q, L, D, policies, u, hL, _, hdeadline, hπ, hlaw, hv⟩ := h
  have hd : (D q : ℝ) < 12 := by linarith
  have hD : D q < 12 := by exact_mod_cast hd
  have hu : ∀ ρ ∈ policies, u ρ = 0 := by
    intro ρ hρ
    exact p503PathZero (L q) (D q) (u ρ) (hL q).1 hD (hlaw ρ hρ)
  rcases hv with hv | hv
  · exact hv.trans (hu π hπ)
  · have himage : u '' policies = {(0 : ℝ)} := by
      ext z
      constructor
      · rintro ⟨ρ, hρ, rfl⟩
        exact Set.mem_singleton_iff.mpr (hu ρ hρ)
      · intro hz
        have hz0 : z = 0 := Set.mem_singleton_iff.mp hz
        exact ⟨π, hπ, (hu π hπ).trans hz0.symm⟩
    rw [hv, himage, csSup_singleton]

theorem verified :
    (WholeReference.model p503Par).accepts p503Data ∧
    (WholeReference.model p503Par).feasible p503Data p503Plan ∧
    (WholeReference.model p503Par).value p503Data p503Plan = (1 : ℝ) ∧
    PlanGraph.Reachable (WholeReference.model p503Par) p503Data p503Plan 1 ∧
    ∀ m : ModelJudge.Model (WholeReference.Input p503Par)
        (WholeReference.Plan p503Par) (WholeReference.Value p503Par),
      (∀ x : m.Raw p503Data, m.feasible p503Data x →
        p503FrozenFragment p503Data.deadline
          (m.observe p503Data x) (m.value p503Data x)) →
      ¬ PlanGraph.Equivalent (WholeReference.model p503Par) m := by
  have ha : (WholeReference.model p503Par).accepts p503Data := p503DataOK
  have hf : (WholeReference.model p503Par).feasible p503Data p503Plan :=
    ⟨p503Links, p503Integrals⟩
  have hv : (WholeReference.model p503Par).value p503Data p503Plan = (1 : ℝ) :=
    p503Success
  have hr : PlanGraph.Reachable (WholeReference.model p503Par)
      p503Data p503Plan 1 := ⟨p503Plan, hf, rfl, hv⟩
  refine ⟨ha, hf, hv, hr, ?_⟩
  intro m hfrag heq
  obtain ⟨x, hx, _, hval⟩ := (heq.2 p503Data ha p503Plan 1).mp hr
  have ht : p503Data.deadline < 12 := by
    change (5 / 2 : ℝ) < 12
    norm_num
  have hz := p503FrozenZero p503Data.deadline
    (m.observe p503Data x) (m.value p503Data x) ht (hfrag x hx)
  have hbad : (1 : ℝ) = 0 := hval.symm.trans hz
  exact one_ne_zero hbad

end
#check _root_.verified
#print axioms verified
