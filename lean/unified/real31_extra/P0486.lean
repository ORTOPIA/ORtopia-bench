open MeasureTheory Set Filter WholeReference
open scoped ENNReal BigOperators Topology
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
namespace Construct
-- The lawful arrival process is unchanged. Increase the selling horizon
-- and inventory together, add one sales milestone, and verify legality.
theorem growLong : ∀ᵐ w ∂μ, ∃ k, 8 < arrival w k := by
  let r := ENNReal.ofReal (waitCDF 1 8 * cdf 1)
  have hr : r < 1 := by
    have e : waitCDF 1 8 * cdf 1 < 1 := by
      norm_num [cdf,waitCDF]
      exact Real.exp_pos _
    exact ENNReal.ofReal_lt_one.mpr e
  let B : Set WholeReference.Path := {w | ∀ k, (w k).1 ≤ 8 ∧ (w k).2 ≤ 1}
  have hz : μ B = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
    refine eventually_of_forall (fun n => ?_)
    have sub : B ⊆ cyl (Finset.range n) (fun _ => 8) (fun _ => 1) :=
      fun _ hw k _ => hw k
    apply le_trans (measure_mono sub)
    rw [independent,Finset.prod_const,Finset.card_range]
  have hn : ∀ᵐ w ∂μ, w ∉ B := by
    rw [ae_iff]; simpa using hz
  filter_upwards [support,positive,hn] with w hs hp hw
  by_contra! nh
  apply hw
  intro k
  refine ⟨le_trans ?_ (nh k),hs k⟩
  exact Finset.single_le_sum (f:=fun i => (w i).1) (fun i _ => (hp i).le)
    (Finset.mem_range.mpr (Nat.lt_succ_self k))
def longData (μ : Measure WholeReference.Path) : GInput p :=
  ⟨8, 2, 1, 1, cdf, fun a => 1-a, 1/2, 1/8, 1, 1, 1/8,
   fun _ => 8, fun _ => some 1, fun _ => none, fun _ => 4 * Real.exp 8, fun _ => 1, μ⟩
theorem validLong (μ : Measure WholeReference.Path) (h : processLaw (longData μ)) :
    legal (longData μ) := by
  have de : ∀ v ∈ Icc (0:ℝ) 1, derivWithin cdf (Icc (0:ℝ) 1) v = 1 := by
    intro v hv
    have g : HasDerivWithinAt cdf 1 (Icc (0:ℝ) 1) v :=
      (hasDerivWithinAt_id v _).congr inside (inside v hv)
    exact g.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hv)
  have cf : ContDiffOn ℝ 1 (fun t : ℝ => 1 - cdf t) (Icc 0 1) :=
    contDiffOn_const.sub (contDiffOn_id.congr inside)
  have price : cdf (1/2) = 1/2 := inside _ (by norm_num)
  have rr : revenueRate (longData μ) = (fun r : ℝ => r * (1 - r)) := by
    funext r
    simp [revenueRate,longData]
  have single (i j : Mark p) (hij : i < j) : False := by
    have e : i = j := Subsingleton.elim (α:=Fin 1) i j
    exact (ne_of_lt hij) e
  refine ⟨by norm_num [longData],by norm_num [longData],zero_lt_one,zero_lt_one,h,
    ?_,?_,cf,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨⟨0,by decide⟩,rfl⟩,?_,?_⟩
  · intro y
    refine ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _),?_,?_⟩
    · intro e
      exact max_eq_left ((min_le_left _ _).trans e.le)
    · intro e
      exact (congrArg (max (0:ℝ)) (min_eq_right e)).trans (max_eq_right zero_le_one)
  · intro a b hab
    exact max_le_max le_rfl (min_le_min hab le_rfl)
  · intro a ha
    have ht : 1-a ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
    exact ⟨ht,by simp [survival,longData,inside _ ht]⟩
  · intro v hv
    simp [longData,survival,inside v hv]
  · rw [rr]
    exact concave
  · norm_num [longData]
  · intro v hv
    change v ∈ Icc (0:ℝ) 1 at hv
    simp only [longData,survival,inside v hv,price]
    nlinarith [sq_nonneg (v-1/2)]
  · norm_num [longData]
  · norm_num [longData,survival,price]
  · exact zero_lt_one
  · exact zero_lt_one
  · norm_num [longData]
  · intro v hv
    have g := de v ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hv.1,hv.2⟩
    exact ⟨g.ge,g.le⟩
  · rw [rr,rev]
    norm_num [longData,survival,price]
  · intro i j hij
    exact (single i j hij).elim
  · intro i
    norm_num [longData,survival,target,price]
    all_goals positivity
  · intro i j hij
    exact (single i j hij).elim

abbrev data := longData μ
theorem legalData : legal data :=
  validLong μ ⟨mass,independent,positive.and growLong⟩
instance prob : IsProbabilityMeasure μ := ⟨mass⟩
theorem nonnegative : ∀ᵐ w ∂μ, ∀ n, 0 ≤ (w n).2 := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have h : Measurable (fun x : WholeReference.Path => x n) := measurable_pi_apply n
  have m : MeasurableSet {w : WholeReference.Path | ¬0 ≤ (w n).2} :=
    (measurableSet_le measurable_const h.snd).compl
  rw [μ,Measure.map_apply pm m]
  have e : path ⁻¹' {w : WholeReference.Path | ¬0 ≤ (w n).2} = ∅ :=
    Set.eq_empty_of_forall_not_mem (fun v hv => hv (u_mem (v (n,true))).1.le)
  rw [e,measure_empty]
end Construct
end

open MeasureTheory Set Filter WholeReference Construct
open scoped ENNReal Topology BigOperators
noncomputable section
namespace Discount
open Classical
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
-- Sell the first unit at zero and the second at a negative price
-- determined only by the already observed first sale time.
def first (w : Path) := (w 0).1
def second (w : Path) := first w + (w 1).1
def charge (t : ℝ) := - (t⁻¹)^2
theorem nonpos (t : ℝ) : charge t ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
def K := 4 * Real.exp 8
theorem kpos : 0 < K := mul_pos (by norm_num) (Real.exp_pos _)
def receipt (w : Path) : ℝ :=
  if 8 < first w then -K else if 8 < second w then 0 else 2 * charge (first w)
def book (w : Path) (t : ℝ) : List Sale :=
  if t < first w then [] else if t < second w then [(first w,0)]
    else [(first w,0),(second w,charge (first w))]
def post : Policy := fun _ s =>
  match s with
  | [] => 0
  | x::_ => charge x.1
def quote (w : Path) (t : ℝ) := if t ≤ first w then 0 else charge (first w)
def offer : (submitted p).Raw data := (post,book,quote,receipt)
theorem shown (w : Path) (t : ℝ) :
    post t (book w t) = if t < first w then 0 else charge (first w) := by
  by_cases h : t < first w <;> by_cases j : t < second w <;> simp [book,h,j,post]
theorem a0 (w : Path) : arrival w 0 = first w := by simp [first,arrival]
theorem a1 (w : Path) : arrival w 1 = second w := by
  rw [arrival,Finset.sum_range_succ];simp [first,second]


theorem stage (w : Path) (gap : ∀ i, 0 < (w i).1) (mark : ∀ i, 0 ≤ (w i).2)
    (n : Nat) :
    let prev := if n = 0 then [] else book w (arrival w n.pred)
    book w (arrival w n) =
      if 2 - (prev.length:ℝ) ≥ 1 ∧ (w n).2 ≥ quote w (arrival w n)
      then prev ++ [(arrival w n,quote w (arrival w n))] else prev := by
  have lt : first w < second w := lt_add_of_pos_right _ (gap 1)
  have sm := Demand.strictArrival w gap
  match n with
  | 0 => norm_num [a0,quote,book,lt,mark 0]
  | 1 =>
    have ok := (nonpos (first w)).trans (mark 1)
    norm_num [a0,a1,quote,book,lt,lt.not_le,lt.not_lt,ok]
  | k+2 =>
    have a : ¬ arrival w (k+1) < second w := by rw [← a1]; exact (sm.monotone (by omega)).not_lt
    have b : ¬ arrival w (k+2) < second w := by rw [← a1]; exact (sm.monotone (by omega)).not_lt
    have c := (lt.le.trans (not_lt.mp a)).not_lt
    have f := (lt.le.trans (not_lt.mp b)).not_lt
    norm_num [book,a,b,c,f]

theorem feasible : (submitted p).feasible data offer := by
  refine ⟨?_,?_,?_⟩
  · rw [← ae_iff]
    change ∀ᵐ w ∂μ, _
    filter_upwards [positive,growLong,nonnegative] with w gap grow mark
    have sm := Demand.strictArrival w gap
    have lt : first w < second w := lt_add_of_pos_right _ (gap 1)
    have g : 0 < first w := gap 0
    refine ⟨gap,?_,?_,?_,?_,?_⟩
    · obtain ⟨n,hn⟩ := grow
      refine ⟨n,?_⟩
      unfold arrival at hn
      rw [←Fin.sum_univ_eq_sum_range (fun i => (w i).1)] at hn
      exact hn
    · intro t ht
      refine ⟨?_,?_,?_⟩
      · intro z;subst t;simp only [offer,shown,quote,if_pos g,if_pos g.le]
      · intro _ e he
        by_cases h : t ≤ first w
        · refine ⟨1,zero_lt_one,?_⟩
          intro a ha
          have low : a < first w := ha.2.1.trans_le h
          simpa only [offer,shown,quote,if_pos low,if_pos h,sub_self,abs_zero] using he
        · refine ⟨t-first w,sub_pos.mpr (not_le.mp h),?_⟩
          intro a ha
          have low : ¬a < first w := by linarith [ha.2.2]
          simpa only [offer,shown,quote,if_neg low,if_neg h,sub_self,abs_zero] using he
      · intro _ e he
        by_cases h : t < first w
        · refine ⟨first w-t,sub_pos.mpr h,?_⟩
          intro a ha
          have low : a < first w := by linarith [ha.2.2]
          simpa only [offer,shown,if_pos low,if_pos h,sub_self,abs_zero] using he
        · refine ⟨1,zero_lt_one,?_⟩
          intro a ha
          have low : ¬a < first w := by linarith [ha.2.1]
          simpa only [offer,shown,if_neg low,if_neg h,sub_self,abs_zero] using he
    · intro n _
      have q := stage w gap mark n
      unfold arrival at q
      simp only [← Fin.sum_univ_eq_sum_range (fun i => (w i).1)] at q
      exact q
    · intro t _
      refine ⟨fun h => if_pos h,?_⟩
      intro n hn
      simp only [Fin.sum_univ_eq_sum_range (fun i => (w i).1)] at hn ⊢
      change arrival w n ≤ t ∧ t < arrival w (n+1) at hn
      change book w t = book w (arrival w n)
      have a := (sm.monotone (Nat.zero_le n))
      rw [a0] at a
      have b := (a.trans hn.1).not_lt
      by_cases z : n=0
      · subst n;rw [a1] at hn;simp [book,b,a0,hn.2,lt]
      · have j := sm.monotone (show 1 ≤ n by omega)
        rw [a1] at j
        simp [book,b,a.not_lt,j.not_lt,(j.trans hn.1).not_lt]
    · intro t u h
      have htu := h.1.2
      by_cases t0 : t < first w
      · by_cases u0 : u < first w <;> by_cases u1 : u < second w <;>
          norm_num [offer,data,longData,book,t0,u0,u1]
      · have u0 := ((not_lt.mp t0).trans htu).not_lt
        by_cases t1 : t < second w
        · by_cases u1 : u < second w <;> norm_num [offer,data,longData,book,t0,t1,u0,u1]
        · have u1 := ((not_lt.mp t1).trans htu).not_lt
          norm_num [offer,data,longData,book,t0,t1,u0,u1]
  · intro t _
    have m : Measurable first := (measurable_pi_apply 0).fst
    have c : Measurable (fun w => charge (first w)) := (m.inv.pow_const 2).neg
    refine ⟨Measurable.ite (measurableSet_le measurable_const m) measurable_const c,?_⟩
    simp only [offer,shown]
    exact Measurable.ite (measurableSet_lt measurable_const m) measurable_const c
  · rw [← ae_iff]
    apply ae_of_all
    intro w
    have v := nonpos (first w)
    by_cases a : 8 < first w
    · norm_num [offer,receipt,data,longData,book,a,p,Mark,K]
    by_cases b : 8 < second w
    · norm_num [offer,receipt,data,longData,book,a,b,p,Mark]
    · norm_num [offer,receipt,data,longData,book,a,b,p,Mark,max_eq_left (neg_nonneg.mpr v)]
      ring


-- The no-arrival probability times the penalty is four. Every
-- admissible reference policy has at most two units of gross sales.
def emptyDay := (Visibility.box data 8)ᶜ
theorem observable : MeasurableSet (Visibility.box data 8) := by
  have m : Measurable (fun w : Path => w 0) := measurable_pi_apply 0
  exact (measurableSet_le m.fst (measurable_const (a:=(8:ℝ)))).inter
    (measurableSet_le m.snd (measurable_const (a:=data.upper)))
theorem probEmpty : (μ emptyDay).toReal = Real.exp (-8) := by
  have e := Visibility.one (p:=p) legalData 8
  change μ (Visibility.box data 8) = ENNReal.ofReal (waitCDF 1 8) at e
  have m := measure_mono (μ:=μ) (subset_univ (Visibility.box data 8))
  have l : 0 ≤ waitCDF 1 8 := by
    unfold waitCDF
    rw [if_neg (by norm_num),sub_nonneg,Real.exp_le_one_iff]
    norm_num
  rw [emptyDay, measure_compl observable (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le m (measure_ne_top _ _),e,mass,ENNReal.toReal_ofReal l]
  norm_num [waitCDF]
theorem paid (s : List Sale) (t : ℝ) (h : ∀ v ∈ s, v.2 ≤ 1) :
    revenueThrough s t ≤ (s.length:ℝ) := by
  have b (z : ℝ) :
      ((s.filter (fun v => decide (v.1 ≤ t))).map Prod.snd).foldl (·+·) z ≤ z + (s.length:ℝ) := by
    induction s generalizing z with
    | nil => simp
    | cons a s ih =>
      have aa := h a (by simp)
      have rec := ih (fun v hv => h v (by simp [hv]))
      by_cases ha : a.1 ≤ t
      · simp [ha];linarith [rec (z+a.2)]
      · simp [ha];linarith [rec z]
  simpa [revenueThrough] using b 0

theorem bound (x : Policy) (w : Path) (hw : ∀ i, (w i).2 ≤ 1)
    (cap : ((sales data x w).length:ℝ) ≤ data.capacity) :
    profit data x w ≤ 2 - emptyDay.indicator (fun _ => K) w := by
  by_cases e : w ∈ emptyDay
  · have miss : 8 < (w 0).1 := lt_of_not_ge (fun h => e ⟨h,hw 0⟩)
    have first : data.horizon < arrival w 0 := by rw [a0];exact miss
    have z : visits data w = 0 := by
      rw [visits,dif_pos (show ∃ k, data.horizon < arrival w k from ⟨0,first⟩),Nat.find_eq_zero]
      exact first
    have nil : sales data x w = [] := by simp [sales,z]
    rw [indicator_of_mem e]
    unfold profit
    dsimp only
    rw [nil]
    norm_num [revenueThrough,salesThrough,target,data,longData,p,Mark,K]
  rw [indicator_of_not_mem e,sub_zero]
  have prices : ∀ v ∈ sales data x w, v.2 ≤ 1 := by
    unfold sales
    generalize visits data w = n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      dsimp only
      split
      · rename_i a
        intro v hv
        rcases List.mem_append.mp hv with hv|hv
        · exact ih v hv
        · rw [List.mem_singleton] at hv
          subst v
          exact a.2.trans (hw n)
      · exact ih
  apply le_trans _ ((paid _ data.horizon prices).trans cap)
  apply sub_le_self
  apply Finset.sum_nonneg
  exact fun _ _ => add_nonneg (mul_nonneg kpos.le (le_max_right _ _)) (mul_nonneg zero_le_one (le_max_right _ _))

theorem reference (x : Policy) (hx : (gold p).feasible data x) :
    (gold p).value data x ≤ -2 := by
  have hi : Integrable (profit data x) μ := hx.1
  have h1 := integrable_const (μ:=μ) (2:ℝ)
  have h2 := (integrable_const (μ:=μ) K).indicator observable.compl
  have cub : ∀ᵐ w ∂μ, ((sales data x w).length:ℝ) ≤ data.capacity := hx.2.2.mono (fun w h => h.1)
  have val : (∫ w, profit data x w ∂μ) ≤ ∫ w, (2:ℝ) - emptyDay.indicator (fun _ => K) w ∂μ := by
    apply integral_mono_ae hi (h1.sub h2)
    filter_upwards [support,cub] with w hw cap
    exact bound x w hw cap
  apply le_trans val
  unfold emptyDay
  rw [integral_sub h1 h2,integral_const,integral_indicator_const _ observable.compl,
      mass,show (μ (Visibility.box data 8)ᶜ).toReal = _ from probEmpty,smul_eq_mul,smul_eq_mul,Real.exp_neg,K]
  norm_num
  field_simp


-- First arrival before 1/R and second waiting time at most one
-- has probability at least 1/(4R). Losses there are at least 2R².
theorem lower (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) : x/2 ≤ waitCDF 1 x := by
  unfold waitCDF
  rw [if_neg hx.not_lt,neg_one_mul,Real.exp_neg]
  have g : (Real.exp x)⁻¹ ≤ 1 - x/2 := by
    rw [← one_div,div_le_iff (Real.exp_pos _)]
    have m := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (show 0 ≤ 1-x/2 by linarith)
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hu)]
  linarith

def early (x : ℝ) := Visibility.pair data x 1
theorem measurable (x : ℝ) : MeasurableSet (early x) := by
  have step (i : Nat) (t : ℝ) :
      MeasurableSet {w : Path | (w i).1 ≤ t ∧ (w i).2 ≤ data.upper} := by
    have m : Measurable (fun w : Path => w i) := measurable_pi_apply i
    exact (measurableSet_le m.fst (measurable_const (a:=t))).inter
      (measurableSet_le m.snd (measurable_const (a:=data.upper)))
  exact (step 0 x).inter (step 1 1)
theorem chance (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) : x/4 ≤ (μ (early x)).toReal := by
  have e := Visibility.two (p:=p) legalData x 1
  change μ (early x) = ENNReal.ofReal (waitCDF 1 x) * ENNReal.ofReal (waitCDF 1 1) at e
  have a := lower x hx hu
  have b := lower 1 zero_lt_one le_rfl
  have na : 0 ≤ waitCDF 1 x := by linarith
  have nb : 0 ≤ waitCDF 1 1 := by linarith
  rw [e, ENNReal.toReal_mul, ENNReal.toReal_ofReal na, ENNReal.toReal_ofReal nb]
  linarith [mul_le_mul a b (by norm_num) na]

theorem losses (R : ℝ) (h : 1 ≤ R) (w : Path) (hw : 0 < first w) :
    (early R⁻¹).indicator (fun _ => 2*R^2) w ≤ -receipt w := by
  by_cases e : w ∈ early R⁻¹
  · have a : first w ≤ R⁻¹ := e.1.1
    have a' : first w ≤ 1 := a.trans (by simpa using one_div_le_one_div_of_le zero_lt_one h)
    have b : (w 1).1 ≤ 1 := e.2.1
    have s : ¬8 < second w := by unfold second;linarith
    have large : R ≤ (first w)⁻¹ := by
      simpa using one_div_le_one_div_of_le hw a
    rw [indicator_of_mem e,receipt,if_neg (by linarith : ¬8 < first w),if_neg s,charge]
    nlinarith [sq_le_sq' (by linarith : - (first w)⁻¹ ≤ R) large]
  · rw [indicator_of_not_mem e]
    unfold receipt
    split_ifs <;> linarith [nonpos (first w), kpos]

theorem unbounded : ¬Integrable receipt μ := by
  intro h
  let m := ∫ w, -receipt w ∂μ
  let R := max 1 (2*m+1)
  have big : 1 ≤ R := le_max_left _ _
  have bigger : 2*m+1 ≤ R := le_max_right _ _
  have pos : 0 < R := by linarith
  have pieces := measurable R⁻¹
  have e : (μ (early R⁻¹)).toReal • (2 * R^2) ≤ m := by
    rw [←integral_indicator_const _ pieces]
    apply integral_mono_ae ((integrable_const _).indicator pieces) h.neg
    filter_upwards [positive] with w hw
    exact losses R big w (hw 0)
  rw [smul_eq_mul] at e
  have lo := chance R⁻¹ (inv_pos.mpr pos) (by simpa using one_div_le_one_div_of_le zero_lt_one big)
  have g := (mul_le_mul_of_nonneg_right lo (show 0 ≤ 2 * R^2 by positivity)).trans e
  have cancel : R⁻¹ / 4 * (2 * R ^ 2) = R / 2 := by
    field_simp
    ring
  linarith
theorem phantom : (submitted p).value data offer = 0 := integral_undef unbounded


end Discount
open Discount

theorem threshold31 :
    (WholeReference.model p).accepts data ∧
    (WholeReference.model p).sense = .max ∧ (submitted p).sense = .max ∧
    (∃ y, (submitted p).feasible data y ∧ (submitted p).value data y = 0) ∧
    (∀ x, (WholeReference.model p).feasible data x → (WholeReference.model p).value data x ≤ -2) :=
  ⟨legalData,rfl,rfl,⟨offer,feasible,phantom⟩,reference⟩

theorem graph31 : ¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := by
  intro same
  obtain ⟨x,hx,_,e⟩ := ((same p).2 data legalData _ _).mpr ⟨offer,feasible,rfl,rfl⟩
  have h : (WholeReference.model p).value data x ≤ -2 := reference x hx
  rw [e,phantom] at h
  norm_num at h
end
