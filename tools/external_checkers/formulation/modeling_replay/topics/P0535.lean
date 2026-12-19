import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
namespace Demand
open MeasureTheory
open scoped ENNReal
noncomputable section
noncomputable def mass (k : ℕ) : ℝ := (1/2 : ℝ) * (1/2 : ℝ)^k
noncomputable def value (k : ℕ) : ℝ := (mass k)⁻¹
theorem unboundedMoment :
    (∀ k, 0 < mass k) ∧ HasSum mass 1 ∧ ¬Summable (fun k => mass k * |value k|) := by
  have hpos : ∀ k, 0 < mass k := by intro k; unfold mass; positivity
  refine ⟨hpos,?_,?_⟩
  · have h := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1/2 : ℝ)
    unfold mass
    norm_num at h ⊢
    exact h
  · have e : (fun k => mass k * |value k|) = (fun _ : ℕ => (1 : ℝ)) := by
      funext k
      rw [value, abs_of_pos (inv_pos.mpr (hpos k)), mul_inv_cancel (ne_of_gt (hpos k))]
    rw [e, summable_const_iff]
    norm_num
#print axioms unboundedMoment
def loss (b h q t : ℝ) := b*max (t-q) 0 + h*max (q-t) 0
theorem costBounds (b h q t : ℝ) (hb : 0<b) (hh : 0<h) :
    min b h * |t-q| ≤ loss b h q t ∧ loss b h q t ≤ max b h * |t-q| := by
  by_cases hx : 0 ≤ t-q
  · have hy : q-t ≤ 0 := by linarith
    simp [loss,abs_of_nonneg hx,max_eq_left hx,max_eq_right hy]
    constructor
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hx
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  · have hx' := le_of_not_ge hx
    have hy : 0 ≤ q-t := by linarith
    have e : |t-q|=q-t := by rw [abs_of_nonpos hx']; ring
    simp [loss,e,max_eq_right hx',max_eq_left hy]
    constructor
    · exact mul_le_mul_of_nonneg_right (min_le_right _ _) hy
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hy
theorem moment {p : Measure ℝ} [IsProbabilityMeasure p] (b h q : ℝ) (hb : 0<b) (hh : 0<h) :
    Integrable (loss b h q) p ↔ Integrable (fun t : ℝ => t) p := by
  have cont : Continuous (loss b h q) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).add
      (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const))
  constructor
  · intro H
    have hmin : 0 < min b h := lt_min hb hh
    have H2 : Integrable (fun t : ℝ => t-q) p := by
      apply (H.div_const (min b h)).mono' (continuous_id.sub continuous_const).aestronglyMeasurable
      exact Filter.eventually_of_forall (fun t => by
        rw [Real.norm_eq_abs]; apply (le_div_iff hmin).mpr
        simpa [mul_comm] using (costBounds b h q t hb hh).1)
    have Ha : Integrable (fun t : ℝ => (t-q)+q) p := H2.add (integrable_const q)
    simpa only [sub_add_cancel] using Ha
  · intro H
    have sq : Integrable (fun t : ℝ => t-q) p := H.sub (integrable_const q)
    apply (sq.abs.const_mul (max b h)).mono' cont.aestronglyMeasurable
    exact Filter.eventually_of_forall (fun t => by
      have nonneg := le_trans (mul_nonneg (le_of_lt (lt_min hb hh)) (abs_nonneg (t-q))) (costBounds b h q t hb hh).1
      rw [Real.norm_eq_abs,abs_of_nonneg nonneg]
      exact (costBounds b h q t hb hh).2)
def trueCost (p : Measure ℝ) (b h q : ℝ) : ℝ≥0∞ :=
    ∫⁻ t, ENNReal.ofReal (loss b h q t) ∂p
theorem finiteTrueCost {p : Measure ℝ} [IsProbabilityMeasure p] (b h q : ℝ) (hb : 0<b) (hh : 0<h) :
    trueCost p b h q < ⊤ ↔ Integrable (fun t : ℝ => t) p := by
  have bound : ∀ t, ‖loss b h q t‖ = loss b h q t := by
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg]
    exact le_trans (mul_nonneg (le_of_lt (lt_min hb hh)) (abs_nonneg _)) (costBounds b h q t hb hh).1
  have hhf := hasFiniteIntegral_iff_norm (μ:=p) (loss b h q)
  simp only [bound] at hhf
  rw [← moment b h q hb hh]
  change (∫⁻ t, ENNReal.ofReal (loss b h q t) ∂p) < ⊤ ↔ _
  rw [← hhf]
  have cont : Continuous (loss b h q) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).add
      (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const))
  exact ⟨fun hf => ⟨cont.aestronglyMeasurable,hf⟩,fun hi => hi.2⟩
theorem realizedHistoryGraph {H : Type} [MeasurableSpace H] (hist : H) (p : Measure ℝ)
    (b h q : ℝ) (z : ℝ≥0∞) :
    (0 ≤ q ∧ z=trueCost p b h q) ↔ ∃ policy : H → ℝ, Measurable policy ∧
      (∀ d, 0 ≤ policy d) ∧ policy hist = q ∧ z=trueCost p b h (policy hist) := by
  constructor
  · rintro ⟨hq,hz⟩
    exact ⟨fun _ => q,measurable_const, fun _ => hq,rfl,hz⟩
  · rintro ⟨policy,_,hp,he,hz⟩
    exact ⟨he ▸ hp hist, he ▸ hz⟩
#print axioms moment
#print axioms finiteTrueCost
#print axioms realizedHistoryGraph
end
end Demand

noncomputable section
namespace NewsvendorTail
open MeasureTheory ProbabilityTheory
open scoped ENNReal
def weights : PMF ℕ := geometricPMF (p := (1/2 : ℝ)) (by norm_num) (by norm_num)
def atom (n : ℕ) : ℝ := (geometricPMFReal (1/2 : ℝ) n)⁻¹
def law : Measure ℝ := weights.toMeasure.map atom
theorem atom_meas : Measurable atom := measurable_of_countable _
instance : IsProbabilityMeasure law := isProbabilityMeasure_map atom_meas.aemeasurable
theorem divergent : (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂law) = ⊤ := by
  have measurableAbs : Measurable (fun x : ℝ => ENNReal.ofReal |x|) := ENNReal.measurable_ofReal.comp continuous_abs.measurable
  rw [law, lintegral_map measurableAbs atom_meas,
    lintegral_countable']
  have tag (n : ℕ) :
      ENNReal.ofReal |atom n| * weights.toMeasure {n} = (1 : ℝ≥0∞) := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    change ENNReal.ofReal |(geometricPMFReal (1/2 : ℝ) n)⁻¹| *
      ENNReal.ofReal (geometricPMFReal (1/2 : ℝ) n) = 1
    have h : 0 < geometricPMFReal (1/2 : ℝ) n := geometricPMFReal_pos (by norm_num) (by norm_num)
    rw [abs_of_pos (inv_pos.mpr h), ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt h)), inv_mul_cancel (ne_of_gt h)]
    norm_num
  simp only [tag, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
theorem inputFailure : ¬ Integrable (fun x : ℝ => x) law := by
  intro h
  have hf := (hasFiniteIntegral_iff_norm _).1 h.2
  simp only [Real.norm_eq_abs, divergent] at hf
  exact lt_irrefl _ hf
def score (p : Measure ℝ) (b h q : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (b * max (x-q) 0 + h * max (q-x) 0) ∂p
def reference (p : Measure ℝ) (q : ℝ) (z : ℝ≥0∞) := 0 ≤ q ∧ score p 1 1 q = z
def candidate (p : Measure ℝ) (q : ℝ) (z : ℝ≥0∞) :=
  Integrable (fun x : ℝ => x) p ∧ reference p q z
theorem whole : reference law 0 ⊤ ∧ ¬candidate law 0 ⊤ := by
  have lossEq (x : ℝ) : 1 * max (x-0) 0 + 1 * max (0-x) 0 = |x| := by
    by_cases hx : 0 ≤ x
    · simp [hx,abs_of_nonneg hx,neg_nonpos.mpr hx]
    · have hn := le_of_not_ge hx
      simp [hn,abs_of_nonpos hn,neg_nonneg.mpr hn]
  refine ⟨⟨le_rfl,?_⟩,fun hc => inputFailure hc.1⟩
  simpa only [score,lossEq] using divergent
#print axioms whole
#print axioms divergent
#print axioms inputFailure
end NewsvendorTail
end

open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace RankLaw
variable {n : ℕ}
def hit (t : ℝ) (x : Fin n → ℝ) : Finset (Fin n) := Finset.univ.filter (fun i => x i ≤ t)
def cell (t : ℝ) (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i => if i ∈ s then Set.Iic t else (Set.Iic t)ᶜ)
theorem membership (x : Fin n → ℝ) (t : ℝ) (s : Finset (Fin n)) :
    x ∈ cell t s ↔ hit t x = s := by
  constructor
  · intro h
    ext i
    have hi := h i (Set.mem_univ i)
    by_cases hx : i ∈ s <;> simpa [cell,hit,hx] using hi
  · intro h i _
    by_cases hi : i ∈ s
    · have hh : i ∈ hit t x := h ▸ hi
      simpa [hi,hit] using hh
    · have hh : i ∉ hit t x := h ▸ hi
      simpa [hi,hit] using hh
theorem measurableCell (t : ℝ) (s : Finset (Fin n)) : MeasurableSet (cell t s) := by
  apply MeasurableSet.pi (Set.to_countable _)
  intro i _
  by_cases h : i ∈ s <;> simp [h,measurableSet_Iic]
theorem cellProb (p : Measure ℝ) [IsProbabilityMeasure p] (t : ℝ) (s : Finset (Fin n)) :
    (Measure.pi (fun _ : Fin n => p)) (cell t s) =
      (p (Set.Iic t))^s.card * (1-p (Set.Iic t))^(n-s.card) := by
  unfold cell
  rw [Measure.pi_pi]
  simp_rw [apply_ite p,prob_compl_eq_one_sub measurableSet_Iic]
  rw [Finset.prod_ite]
  have e₁ : Finset.univ.filter (fun i => i ∈ s) = s := by ext i; simp
  have e₂ : Finset.univ.filter (fun i => i ∉ s) = sᶜ := by ext i; simp
  simp [e₁,e₂,Finset.card_compl]
def masks (k n : ℕ) : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset.filter (fun s => k ≤ s.card)
theorem partition (t : ℝ) (k : ℕ) : {x : Fin n → ℝ | k ≤ (hit t x).card} =
    ⋃ s ∈ masks k n, cell t s := by
  ext x
  simp only [Set.mem_setOf_eq,Set.mem_iUnion,exists_prop,membership]
  constructor
  · intro h
    exact ⟨hit t x, by simp [masks,h], rfl⟩
  · rintro ⟨s,hs,he⟩
    simpa [masks,←he] using hs
theorem binomial (p : Measure ℝ) [IsProbabilityMeasure p] (t : ℝ) (k : ℕ) :
    (Measure.pi (fun _ : Fin n => p)) {x | k ≤ (hit t x).card} =
    ∑ j ∈ Finset.range (n+1), if k ≤ j then
     (n.choose j : ℝ≥0∞) * (p (Set.Iic t))^j * (1-p (Set.Iic t))^(n-j) else 0 := by
  rw [partition,measure_biUnion_finset]
  · simp_rw [cellProb]
    unfold masks
    rw [Finset.sum_filter]
    calc
      _ = ∑ j ∈ Finset.range (n+1), ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          (if k ≤ s.card then (p (Set.Iic t))^s.card * (1-p (Set.Iic t))^(n-s.card) else 0) := by
            rw [Finset.sum_powerset]; simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        have h := Finset.sum_powersetCard j (Finset.univ : Finset (Fin n)) (fun l =>
          if k ≤ l then (p (Set.Iic t))^l * (1-p (Set.Iic t))^(n-l) else 0)
        by_cases hk : k ≤ j <;> simpa [hk,nsmul_eq_mul,mul_assoc] using h
  · intro s hs u hu hsu
    change Disjoint (cell t s) (cell t u)
    rw [Set.disjoint_left]
    exact fun x hx hy => hsu (((membership x t s).1 hx).symm.trans ((membership x t u).1 hy))
  · exact fun s _ => measurableCell t s
-- The rank convention is frozen in the benchmark, including repeated observations.
theorem quantileCdf (p : Measure ℝ) [IsProbabilityMeasure p] (k : ℕ) (Q : (Fin n → ℝ) → ℝ)
    (rank : ∀ x t, Q x ≤ t ↔ k ≤ (hit t x).card) :
    Measurable Q ∧ ∀ t, (Measure.pi (fun _ : Fin n => p)) {x | Q x ≤ t} =
    ∑ j ∈ Finset.range (n+1), if k ≤ j then
      (n.choose j : ℝ≥0∞) * (p (Set.Iic t))^j * (1-p (Set.Iic t))^(n-j) else 0 := by
  have ev (t : ℝ) : {x | Q x ≤ t} = {x | k ≤ (hit t x).card} := by ext x; exact rank x t
  constructor
  · apply measurable_of_Iic
    intro t
    change MeasurableSet {x | Q x ≤ t}
    rw [ev,partition]
    exact MeasurableSet.iUnion (fun s => MeasurableSet.iUnion (fun _ => measurableCell t s))
  · intro t
    rw [ev,binomial]
-- Construct the actual k-th observed value without discarding repeated indices.
def eligibleValues (k : ℕ) (x : Fin n → ℝ) : Finset ℝ :=
  (Finset.univ.image x).filter (fun t => k ≤ (hit t x).card)
theorem eligible_nonempty (k : ℕ) (hn : 0 < n) (hk : k ≤ n) (x : Fin n → ℝ) :
    (eligibleValues k x).Nonempty := by
  classical
  let vals : Finset ℝ := Finset.univ.image x
  have ne : vals.Nonempty := ⟨x ⟨0,hn⟩, Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  let t := vals.max' ne
  have mem : t ∈ vals := Finset.max'_mem _ _
  have allhit : hit t x = Finset.univ := by
    ext i; simp only [hit,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact Finset.le_max' vals (x i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  refine ⟨t, Finset.mem_filter.mpr ⟨mem,?_⟩⟩
  simpa [allhit] using hk
def statistic (k : ℕ) (hn : 0 < n) (hk : k ≤ n) (x : Fin n → ℝ) : ℝ :=
  (eligibleValues k x).min' (eligible_nonempty k hn hk x)
theorem statisticRank (k : ℕ) (hk0 : 0 < k) (hk : k ≤ n) (x : Fin n → ℝ) (t : ℝ) :
    statistic k (hk0.trans_le hk) hk x ≤ t ↔ k ≤ (hit t x).card := by
  classical
  constructor
  · intro h
    have hs := Finset.mem_filter.mp (Finset.min'_mem _ (eligible_nonempty k (hk0.trans_le hk) hk x))
    apply hs.2.trans (Finset.card_le_card ?_)
    intro i hi
    simp only [hit,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact hi.trans h
  · intro h
    have hpos : 0 < (hit t x).card := hk0.trans_le h
    let a := (hit t x).image x
    have ha : a.Nonempty := (Finset.card_pos.mp hpos).image x
    let m := a.max' ha
    have hm : m ∈ a := Finset.max'_mem _ _
    obtain ⟨j,hj,hjm⟩ := Finset.mem_image.mp hm
    have hmt : m ≤ t := by simpa [hit,hjm] using hj
    apply le_trans _ hmt
    apply Finset.min'_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hjm⟩,h.trans (Finset.card_le_card ?_)⟩
    intro i hi
    simp only [hit,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Finset.le_max' a (x i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
theorem providedStatistic (p : Measure ℝ) [IsProbabilityMeasure p] (k : ℕ) (hk0 : 0 < k) (hk : k ≤ n) :
    Measurable (statistic k (hk0.trans_le hk) hk) ∧ ∀ t,
      (Measure.pi (fun _ : Fin n => p)) {x | statistic k (hk0.trans_le hk) hk x ≤ t} =
      ∑ j ∈ Finset.range (n+1), if k ≤ j then (n.choose j : ℝ≥0∞) *
        (p (Set.Iic t))^j * (1-p (Set.Iic t))^(n-j) else 0 :=
  quantileCdf p k _ (statisticRank k hk0 hk)
#print axioms providedStatistic
theorem ratio (cost base tol : ℝ) (h : 0 < base) :
    (cost-base)/base ≤ tol ↔ cost ≤ (1+tol)*base := by rw [div_le_iff h]; constructor <;> intro z <;> nlinarith
theorem recoverOrder (raw optimum : ℝ)
    (nonneg : 0 ≤ raw → optimum = raw) (negative : raw < 0 → optimum = 0) :
    optimum = max 0 raw := by
  by_cases h : 0 ≤ raw
  · simpa [max_eq_right h] using nonneg h
  · simpa [max_eq_left (le_of_lt (lt_of_not_ge h))] using negative (lt_of_not_ge h)
theorem quantileSlopes (b h left right : ℝ) (hb : 0<b) (hh : 0<h)
    (hl : left ≤ b/(b+h)) (hr : b/(b+h) ≤ right) :
    -b + (b+h)*left ≤ 0 ∧ 0 ≤ -b + (b+h)*right := by
  have s : 0 < b+h := add_pos hb hh
  rw [le_div_iff s] at hl
  rw [div_le_iff s] at hr
  constructor <;> nlinarith
theorem sameReport (base test eps : ℝ) (hb : 0 < base) :
  ((test-base)/base ≤ eps) ↔ test ≤ base + eps*base := by
  rw [ratio test base eps hb]
  ring_nf
#print axioms recoverOrder
#print axioms quantileSlopes
#print axioms sameReport
#print axioms binomial
#print axioms quantileCdf
#print axioms ratio
end RankLaw
end

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace NewsvendorWhole
theorem zeroCost (p : Measure ℝ) [IsProbabilityMeasure p] (b h q : ℝ) (hb : 0<b) (hh : 0<h) :
    Demand.trueCost p b h q = 0 ↔ p {q} = 1 := by
  have cont : Continuous (Demand.loss b h q) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).add
      (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const))
  have point (t : ℝ) : ENNReal.ofReal (Demand.loss b h q t) = 0 ↔ t = q := by
    rw [ENNReal.ofReal_eq_zero]
    constructor
    · intro H
      have hprod := le_trans (Demand.costBounds b h q t hb hh).1 H
      have ht : |t-q| ≤ 0 := nonpos_of_mul_nonpos_right hprod (lt_min hb hh)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)
    · rintro rfl; simp [Demand.loss]
  change (∫⁻ t, ENNReal.ofReal (Demand.loss b h q t) ∂p) = 0 ↔ _
  refine (lintegral_eq_zero_iff (μ:=p) (f:=fun t => ENNReal.ofReal (Demand.loss b h q t)) (ENNReal.measurable_ofReal.comp cont.measurable)).trans ?_
  have hmass := ae_mem_iff_measure_eq (μ:=p) (MeasurableSet.singleton q).nullMeasurableSet
  rw [measure_univ] at hmass
  apply Iff.trans _ hmass
  constructor
  · intro H; filter_upwards [H] with t ht; exact (point t).1 ht
  · intro H; filter_upwards [H] with t ht; exact (point t).2 ht
theorem zeroHistory (p : Measure ℝ) [IsProbabilityMeasure p] (q : ℝ) (h : p {q} = 1)
    {n k : ℕ} (hk0 : 0<k) (hk : k≤n) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => p), RankLaw.statistic k (hk0.trans_le hk) hk x = q := by
  classical
  let s : Set (Fin n → ℝ) := Set.univ.pi (fun _ => {q})
  have hm : MeasurableSet s := MeasurableSet.pi Set.countable_univ (fun _ _ => MeasurableSet.singleton q)
  have mass : (Measure.pi (fun _ : Fin n => p)) s = 1 := by simp [s,Measure.pi_pi,h]
  have has : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => p), x ∈ s :=
    (ae_mem_iff_measure_eq hm.nullMeasurableSet).2 (by simpa using mass)
  filter_upwards [has] with x hx
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.min'_mem _ (RankLaw.eligible_nonempty k (hk0.trans_le hk) hk x))).1
  exact hj.symm.trans (hx j (Set.mem_univ _))
theorem reportAndGraph {H : Type} [MeasurableSpace H] (d : H) (p : Measure ℝ) [IsProbabilityMeasure p]
    (b h q : ℝ) (hb : 0<b) (hh : 0<h) (z : ℝ≥0∞) {n k : ℕ} (hk0 : 0<k) (hk : k≤n) :
    ((0 ≤ q ∧ z=Demand.trueCost p b h q) ↔ ∃ policy : H → ℝ, Measurable policy ∧
      (∀ x, 0 ≤ policy x) ∧ policy d = q ∧ z=Demand.trueCost p b h (policy d)) ∧
    (Demand.trueCost p b h q < ⊤ ↔ Integrable (fun t : ℝ => t) p) ∧
    (Demand.trueCost p b h q = 0 ↔ p {q} = 1) ∧
    (Demand.trueCost p b h q = 0 → ∀ᵐ x ∂Measure.pi (fun _ : Fin n => p),
      RankLaw.statistic k (hk0.trans_le hk) hk x = q) :=
  ⟨Demand.realizedHistoryGraph _ _ _ _ _ _,Demand.finiteTrueCost _ _ _ hb hh,
    zeroCost _ _ _ _ hb hh, fun hz => zeroHistory _ _ ((zeroCost _ _ _ _ hb hh).1 hz) hk0 hk⟩
def joint (p : Measure ℝ) (n : ℕ) := p.prod (Measure.pi (fun _ : Fin n => p))
theorem recouple (p : Measure ℝ) [IsProbabilityMeasure p] {n : ℕ} (d : Fin n → ℝ) :
    (joint p n).map Prod.fst = p ∧ (joint p n).map Prod.snd = Measure.pi (fun _ : Fin n => p) ∧
    (∃ w : ℝ × (Fin n → ℝ), w.2=d) ∧ ∀ t (v : Fin n → ℝ),
      joint p n ((Iic t) ×ˢ Set.univ.pi (fun i => Iic (v i))) =
        p (Iic t) * ∏ i, p (Iic (v i)) := by
  refine ⟨by simp [joint],by simp [joint],⟨(0,d),rfl⟩,?_⟩
  intro t v
  rw [joint,Measure.prod_prod,Measure.pi_pi]
def observedZero : Finset (Fin 8) := {0,1,2,3}
def futureZero : Finset (Fin 8) := {0,1,2,4}
theorem couplingDifference :
    observedZero.card = 4 ∧ futureZero.card = 4 ∧
    (observedZero ∩ futureZero).card = 3 ∧
    ((observedZero ∩ futureZero).card : ℚ)/8 ≠ ((observedZero.card : ℚ)/8)*(futureZero.card/8 : ℚ) := by
  have a : observedZero.card = 4 := by decide
  have b : futureZero.card = 4 := by decide
  have c : (observedZero ∩ futureZero).card = 3 := by decide
  rw [a,b,c]; norm_num
#print axioms recouple
#print axioms couplingDifference
#print axioms zeroCost
#print axioms zeroHistory
#print axioms reportAndGraph
end NewsvendorWhole
end