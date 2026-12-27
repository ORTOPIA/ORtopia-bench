import Submission
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
namespace Switch41
open WholeReference MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
-- Six streams of positive, repeated two-point inter-renewal times.  The
-- product law is verified on every finite joint prefix, from a single
-- probability space. No exceptional outcome or fake counting path is used.
def bit (t : ℝ) : Bool := decide (1/2 ≤ t)
def shift (t : ℝ) := if t < 1/2 then 2*t else 2*t-1
def digit : ℝ → ℕ → Bool
  | t, 0 => bit t
  | t, n+1 => digit (shift t) n

def block (s : ℕ → Bool) (n : ℕ) :=
  {t : ℝ | t ∈ Ico (0:ℝ) 1 ∧ ∀ k < n, digit t k = s k}

theorem word (s : ℕ → Bool) (n : ℕ) :
    ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ b-a = (1/2:ℝ)^n ∧ block s n = Ico a b := by
  induction n generalizing s with
  | zero =>
    refine ⟨0,1,le_rfl,le_rfl,by norm_num,?_⟩
    ext t
    simp [block]
  | succ n ih =>
    obtain ⟨a,b,ha,hb,hab,e⟩ := ih (fun k => s (k+1))
    have step (t : ℝ) :
        t ∈ block s (n+1) ↔ t ∈ Ico (0:ℝ) 1 ∧ bit t = s 0 ∧ shift t ∈ Ico a b := by
      rw [←e]
      constructor
      · rintro ⟨ht,hs⟩
        refine ⟨ht,hs 0 (Nat.zero_lt_succ _),?_, fun k hk => hs (k+1) (Nat.succ_lt_succ hk)⟩
        obtain ⟨ht1,ht2⟩ := ht
        unfold shift
        split <;> constructor <;> linarith
      · rintro ⟨ht,hbit,_,hprev⟩
        refine ⟨ht,?_⟩
        intro k hk
        cases k with
        | zero => exact hbit
        | succ k => exact hprev k (Nat.lt_of_succ_lt_succ hk)
    rw [pow_succ]
    cases he : s 0 with
    | false =>
      refine ⟨a/2,b/2,by linarith,by linarith,by linarith,?_⟩
      ext t
      rw [step,he]
      simp only [bit,decide_eq_false_iff_not,not_le,mem_Ico]
      constructor
      · rintro ⟨_,ht,h1,h2⟩
        rw [shift,if_pos ht] at h1 h2
        constructor <;> linarith
      · rintro ⟨h1,h2⟩
        rw [shift,if_pos (show t < 1/2 by linarith)]
        exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩
    | true =>
      refine ⟨(1+a)/2,(1+b)/2,by linarith,by linarith,by linarith,?_⟩
      ext t
      rw [step,he]
      simp only [bit,decide_eq_true_eq,mem_Ico]
      constructor
      · rintro ⟨_,ht,h1,h2⟩
        rw [shift,if_neg (not_lt.mpr ht)] at h1 h2
        constructor <;> linarith
      · rintro ⟨h1,h2⟩
        rw [shift,if_neg (show ¬ t < 1/2 by linarith)]
        exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩

def law : Measure ℝ := volume.restrict (Ico 0 1)
theorem probability : IsProbabilityMeasure law := by
  constructor
  simp [law,Real.volume_Ico]
abbrev Six := Fin 6
def toss (w : ℝ) (i : Six) (k : ℕ) := digit w (6*k+i.val)
theorem iid (s : Six → ℕ → Bool) (n : ℕ) :
    law {w | ∀ i k, k < n → toss w i k = s i k} =
      ENNReal.ofReal ((1/2:ℝ)^(6*n)) := by
  let bits := fun k => s ⟨k%6,Nat.mod_lt k (by decide)⟩ (k/6)
  obtain ⟨a,b,_,_,hab,eq⟩ := word bits (6*n)
  rw [law,Measure.restrict_apply' measurableSet_Ico]
  suffices e : {w | ∀ i k, k < n → toss w i k = s i k} ∩ Ico (0:ℝ) 1 = block bits (6*n) by
    rw [e,eq,Real.volume_Ico,hab]
  ext w
  constructor
  · rintro ⟨h,hw⟩
    refine ⟨hw,?_⟩
    intro k hk
    have hx := h ⟨k%6,Nat.mod_lt k (by decide)⟩ (k/6) (by omega)
    simp only [toss,Nat.div_add_mod] at hx
    exact hx
  · rintro ⟨hw,h⟩
    refine ⟨?_,hw⟩
    intro i k hk
    have e := h (6*k+i.val) (by omega)
    have g : (⟨(6*k+i.val)%6,Nat.mod_lt _ (by decide)⟩ : Six) = i := Fin.ext (by simp;omega)
    dsimp only [bits] at e
    rw [g,show (6*k+i.val)/6 = k by omega] at e
    exact e

-- S11 uses the more variable pair. All six laws have finite eighth moments.
def amplitude (i : Six) : ℝ := if i=2 then 3/4 else 1/2
def sample (i : Six) (b : Bool) := if b then 1+amplitude i else 1-amplitude i
def raw (w : ℝ) (i : Six) (k : ℕ) := sample i (toss w i k)
def moment (i : Six) (m : ℕ) := ((sample i true)^m + (sample i false)^m)/2
def var (i : Six) := moment i 2 - (moment i 1)^2
theorem primitives (i : Six) :
    (∀ b, 1/4 ≤ sample i b) ∧ moment i 1 = 1 ∧ 0 < var i ∧ 0 < moment i 8 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro b
    cases b <;> by_cases hi : i=2 <;> norm_num [sample,amplitude,hi]
  all_goals by_cases hi : i=2 <;> norm_num [var,moment,sample,amplitude,hi]
theorem nonexplosion (w : ℝ) (i : Six) (k : ℕ) :
    (k:ℝ)/4 ≤ ∑ j ∈ Finset.range k, raw w i j := by
  have h := Finset.sum_le_sum (s:=Finset.range k)
    (fun j _ => (primitives i).1 (toss w i j))
  simpa only [raw,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div] using h
-- The registered scaling with first-order coefficient f and correction g.
def scale (f g : ℝ) (n : ℕ) := (n:ℝ)*f+ (⌊Real.sqrt n⌋₊:ℝ)*g+1/32
theorem positiveRate {f g : ℝ} (hf : 0 < f) (hg : 0 ≤ g) (n : ℕ) :
    0 < scale f g n := by
  unfold scale
  positivity
theorem sqrtTop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (b^2))] with n hn
    rcases le_total b 0 with h|h
    · exact h.trans (Real.sqrt_nonneg _)
    · exact (Real.le_sqrt h (Nat.cast_nonneg n)).mpr hn

theorem scaled (f g : ℝ) :
    Tendsto (fun n : ℕ => (scale f g n - n*f) / Real.sqrt n) atTop (𝓝 g) := by
  have top := sqrtTop
  have small := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop top
  have gap : Tendsto (fun n : ℕ => (Real.sqrt n - (⌊Real.sqrt n⌋₊:ℝ))/Real.sqrt n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small ?_ ?_
    · exact fun n => div_nonneg (sub_nonneg.mpr (Nat.floor_le (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
    · intro n
      exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (Real.sqrt n)]) (Real.sqrt_nonneg _)
  have h := ((tendsto_const_nhds (x:=g)).sub (gap.mul_const g)).add
    ((tendsto_const_nhds (x:=(1/32:ℝ))).div_atTop top)
  simp only [zero_mul,sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [top.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  have nz : Real.sqrt n ≠ 0 := ne_of_gt hn
  unfold scale
  field_simp
  ring

theorem firstOrder (f g : ℝ) :
    Tendsto (fun n : ℕ => scale f g n / n) atTop (𝓝 f) := by
  have top := sqrtTop
  have h := ((scaled f g).div_atTop top).add_const f
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (0:ℝ))] with n hn
  have hp : 0 < (n:ℝ) := hn
  have nz : (n:ℝ) ≠ 0 := hp.ne'
  rw [div_div, ← sq, Real.sq_sqrt hp.le]
  field_simp
  ring

abbrev I := Fin 2
abbrev Alloc := I → I → ℝ
def lam (i : I) : ℝ := if i=0 then 1 else 3
def mu (_ _ : I) : ℝ := 2
def muHat (i j : I) : ℝ := if i=0 ∧ j=0 then 1 else 0
def alpha (_ : I) : ℝ := 4
def beta (_ : I) : ℝ := 1/2
def discount : ℝ := 1
def holding (i : I) : ℝ := if i=0 then 2 else 1
theorem costs : 0 < discount ∧ (∀ i, 0 < holding i) ∧
    holding 1 * alpha 1 < holding 0 * alpha 0 ∧
    (75:ℝ)/176 < 9/20 ∧ (9:ℝ)/20 < 1/2 := by
  refine ⟨by norm_num [discount],?_,by norm_num [holding,alpha],by norm_num,by norm_num⟩
  intro i
  unfold holding
  split <;> norm_num
theorem data :
    (∀ i j, 0 < lam i ∧ 0 < mu i j ∧ lam i ≠ mu i j ∧ mu i j = alpha i * beta j ∧
      (∀ n, 0 < scale (lam i) 0 n ∧ 0 < scale (mu i j) (muHat i j) n)) ∧
    (∑ i, lam i / alpha i) = 1 ∧ (∑ j, beta j) = 1 := by
  refine ⟨?_,by norm_num [Fin.sum_univ_two,alpha,lam],by norm_num [Fin.sum_univ_two,beta]⟩
  intro i j
  have ha : 0 < lam i := by unfold lam; split <;> norm_num
  have hm : 0 < mu i j := by norm_num [mu]
  have hg : 0 ≤ muHat i j := by unfold muHat; split <;> norm_num
  refine ⟨ha,hm,?_,by norm_num [mu,alpha,beta],fun n => ⟨positiveRate ha le_rfl n,positiveRate hm hg n⟩⟩
  unfold lam mu; split <;> norm_num

-- Static LP (2.7). Characterize its full optimal segment, not two
-- guessed feasible matrices. The high mode has a faster server on S11.
def feasible (x : Alloc) (ρ : ℝ) :=
  (∀ i k, 0 ≤ x i k) ∧ (∀ i, (∑ k, x i k*mu i k) = lam i) ∧
    ∀ k, (∑ i, x i k) ≤ ρ
def row (a b : ℝ) (j : I) : ℝ := if j=0 then a else b
def segment (u : ℝ) : Alloc :=
  fun i => if i=0 then row u (1/2-u) else row (1-u) (1/2+u)
def low := segment 0
def high := segment (1/2)

theorem casesI (i : I) : i=0 ∨ i=1 := by
  have h := i.isLt
  rcases show i.val = 0 ∨ i.val = 1 by omega with e|e
  · left; exact Fin.ext e
  · right; exact Fin.ext e

theorem lower {x : Alloc} {ρ : ℝ} (h : feasible x ρ) : 1 ≤ ρ := by
  obtain ⟨_,hr,hc⟩ := h
  have a := hr 0; have b := hr 1
  have c := hc 0; have d := hc 1
  norm_num [mu,lam,Fin.sum_univ_two] at a b c d
  linarith

theorem face (x : Alloc) : feasible x 1 ↔
    ∃ u ∈ Icc (0:ℝ) (1/2), x = segment u := by
  constructor
  · rintro ⟨hn,hr,hc⟩
    have a := hr 0; have b := hr 1
    have c := hc 0; have d := hc 1
    norm_num [mu,lam,Fin.sum_univ_two] at a b c d
    refine ⟨x 0 0,⟨hn _ _,by linarith [hn 0 1]⟩,?_⟩
    funext i k
    rcases casesI i with rfl|rfl <;> rcases casesI k with rfl|rfl <;>
      norm_num [segment,row] <;> linarith
  · rintro ⟨u,⟨h0,h1⟩,rfl⟩
    refine ⟨?_,?_,?_⟩
    · intro i k
      rcases casesI i with rfl|rfl <;> rcases casesI k with rfl|rfl <;>
        norm_num [segment,row] <;> linarith
    · intro i
      rcases casesI i with rfl|rfl <;> norm_num [segment,row,Fin.sum_univ_two,lam,mu] <;> ring
    · intro k
      rcases casesI k with rfl|rfl <;> norm_num [segment,row,Fin.sum_univ_two]

def arrival (i : I) : Six := ⟨i.val,by omega⟩
def service (i j : I) : Six := ⟨2+2*i.val+j.val,by omega⟩
def drift (x : Alloc) := ∑ i, (0 - ∑ k, muHat i k * x i k) / alpha i
def variance (x : Alloc) := ∑ i,
  (lam i * var (arrival i) + ∑ k, mu i k * var (service i k) * x i k) / (alpha i)^2

theorem lowNe : low ≠ high := by
  intro heq
  have e := congrArg (fun x : Alloc => x 0 0) heq
  norm_num [low, high, segment, row] at e

theorem moments :
    drift low = 0 ∧ drift high = -1/8 ∧
    variance low = 1/8 ∧ variance high = 37/256 := by
  norm_num [Fin.sum_univ_two,low,high,drift,variance,muHat,lam,alpha,mu,segment,
    row,arrival,service,var,moment,sample,amplitude,Fin.ext_iff]

theorem tradeoff :
    feasible low 1 ∧ feasible high 1 ∧ low ≠ high ∧
    drift high < drift low ∧ 0 < variance low ∧ variance low < variance high := by
  obtain ⟨hl,hh,vl,vh⟩ := moments
  refine ⟨(face _).mpr ⟨0,by norm_num,rfl⟩,(face _).mpr ⟨1/2,by norm_num,rfl⟩,
    lowNe,by rw [hl,hh]; norm_num,by rw [vl]; norm_num,by rw [vl,vh]; norm_num⟩

-- Pointwise diffusion feedback only.  The finite queue's sampled policy
-- has its own (strict) comparison in the reference and agrees on ties.
def standard (lo hi : Alloc) (z w : ℝ) : Alloc := if w ≤ z then lo else hi
def candidate (lo hi : Alloc) (z w : ℝ) : Alloc := submittedDiffusion lo hi z w
def finiteSample (lo hi : Alloc) (z w : ℝ) : Alloc := if w < z then lo else hi
theorem sampled (z w : ℝ) : finiteSample low high z w = submittedSample low high z w := rfl
theorem tie (z : ℝ) : standard low high z z = low ∧ candidate low high z z = high ∧
    standard low high z z ≠ candidate low high z z := by
  simp [standard,candidate,submittedDiffusion,lowNe]

-- The feedback equation M(w) is specified on all nonnegative workloads.
-- A threshold shift cannot fix the discrepancy for every initial state.
theorem discrepancy {z : ℝ} (hz : 0 < z) (q : ℝ) :
    ∃ w : ℝ, 0 ≤ w ∧ standard low high z w ≠ candidate low high q w := by
  by_cases h : q ≤ z
  · exact ⟨z,hz.le,by simp [standard,candidate,submittedDiffusion,not_lt.mpr h,lowNe]⟩
  · refine ⟨(z+q)/2,by linarith,?_⟩
    rw [standard,if_neg (show ¬(z+q)/2 ≤ z by linarith),candidate,submittedDiffusion,
      if_pos (show (z+q)/2 < q by linarith)]
    exact lowNe.symm

-- This is a pointwise initial decision, not an assertion of a change in
-- running cost. No assertion is made about the occupation time of {z}.
theorem initial {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z₀ : Ω → ℝ) {z q w : ℝ} (hw : standard low high z w ≠ candidate low high q w)
    (h : ∀ᵐ ω ∂μ, Z₀ ω = w) :
    μ {ω | standard low high z (Z₀ ω) ≠ candidate low high q (Z₀ ω)} = 1 := by
  rw [← measure_univ (μ:=μ)]
  apply measure_congr
  filter_upwards [h] with ω hω
  change (standard low high z (Z₀ ω) ≠ candidate low high q (Z₀ ω)) = True
  simp [hω,hw]

-- Optional report in formula grid_reporting: the feedback component
-- differs on any grid containing w, irrespective of the reported values.
def report (G : Set ℝ) (M : ℝ → Alloc) (V : ℝ → ℝ) :=
  {r : ℝ × Alloc × ℝ | r.1 ∈ G ∧ r.2.1 = M r.1 ∧ r.2.2 = V r.1}
theorem reports {z q w : ℝ} (hw : standard low high z w ≠ candidate low high q w)
    (G : Set ℝ) (hg : w ∈ G) (V U : ℝ → ℝ) :
    report G (standard low high z) V ≠ report G (candidate low high q) U := by
  intro e
  have h : (w,standard low high z w,V w) ∈ report G (standard low high z) V :=
    ⟨hg,rfl,rfl⟩
  rw [e] at h
  exact hw h.2.1

theorem witness :
    (∀ x ρ, feasible x ρ → 1 ≤ ρ) ∧
    (∀ x, feasible x 1 ↔ ∃ u ∈ Icc (0:ℝ) (1/2), x = segment u) ∧
    feasible low 1 ∧ feasible high 1 ∧ low ≠ high ∧
    drift high < drift low ∧ 0 < variance low ∧ variance low < variance high ∧
    ∀ z : ℝ, 0 < z → ∀ q : ℝ, ∃ w : ℝ, 0 ≤ w ∧
      standard low high z w ≠ candidate low high q w ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Z₀ : Ω → ℝ), (∀ᵐ ω ∂μ, Z₀ ω = w) →
        μ {ω | standard low high z (Z₀ ω) ≠ candidate low high q (Z₀ ω)} = 1) ∧
      (∀ V U : ℝ → ℝ, report {w} (standard low high z) V ≠ report {w} (candidate low high q) U) := by
  obtain ⟨a,b,c,d,e,f⟩ := tradeoff
  refine ⟨fun _ _ => lower,face,a,b,c,d,e,f,?_⟩
  intro z hz q
  obtain ⟨w,hw,ne⟩ := discrepancy hz q
  exact ⟨w,hw,ne,fun μ _ Z₀ h => initial μ Z₀ ne h,reports ne _ (mem_singleton _)⟩
end
end Switch41
#print axioms Switch41.probability
#print axioms Switch41.iid
#print axioms Switch41.primitives
#print axioms Switch41.nonexplosion
#print axioms Switch41.scaled
#print axioms Switch41.firstOrder
#print axioms Switch41.costs
#print axioms Switch41.data
#print axioms Switch41.moments
#print axioms Switch41.sampled
#print axioms Switch41.tie
#print axioms Switch41.witness
