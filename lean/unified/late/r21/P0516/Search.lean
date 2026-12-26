import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
namespace BenchmarkWitness
noncomputable section
open Set MeasureTheory
open scoped Interval
def price (p : ℝ) := 1/100 ≤ p ∧ p ≤ 2
def curve (p : ℝ) := 28995/40000 - (9597/40000)*p
def b : ℝ := 1/100
def h : ℝ := 99/100
def profit (p y x : ℝ) :=
  p * min x y - b * max (x-y) 0 - h * max (y-x) 0
def Q (p y : ℝ) := (∫ u in (-1:ℝ)..1, profit p y (curve p + u)) / 2
def left (p y u : ℝ) := (p+h)*u + ((p+h)*curve p-h*y)
def right (p y u : ℝ) := (-b)*u + ((p+b)*y-b*curve p)
def cut (p : ℝ) := (p+2*b-1)/(p+1)
def bestStock (p : ℝ) := curve p + cut p
def envelope (p y z : ℝ) :=
  ((p+h)*((z^2-(-1:ℝ)^2)/2)+(z-(-1))*((p+h)*curve p-h*y)
   + ((-b)*((1^2-z^2)/2)+(1-z)*((p+b)*y-b*curve p)))/2
theorem identity (p y u : ℝ) (hp : price p) :
    profit p y (curve p + u) = min (left p y u) (right p y u) := by
  have hp' := hp.1
  have ha : 0 ≤ p+1 := by linarith
  unfold profit left right b h
  rcases le_total (curve p+u) y with e|e
  · rw [min_eq_left e, max_eq_right (sub_nonpos.mpr e), max_eq_left (sub_nonneg.mpr e)]
    rw [min_eq_left (by nlinarith [mul_nonneg ha (sub_nonneg.mpr e)])]
    ring
  · rw [min_eq_right e, max_eq_left (sub_nonneg.mpr e), max_eq_right (sub_nonpos.mpr e)]
    rw [min_eq_right (by nlinarith [mul_nonneg ha (sub_nonneg.mpr e)])]
    ring
theorem affine (a b l r : ℝ) :
    (∫ x in l..r, a*x+b) = a*((r^2-l^2)/2)+(r-l)*b := by
  rw [intervalIntegral.integral_add (by exact (continuous_const.mul continuous_id).intervalIntegrable _ _)
    (by exact continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
theorem splitQ (p y z : ℝ) (hp : price p) (hz : z ∈ Icc (-1:ℝ) 1) :
    Q p y ≤ envelope p y z ∧ (y = curve p + z → Q p y = envelope p y z) := by
  let f := fun u => profit p y (curve p+u)
  have hf : Continuous f := by dsimp only [f,profit]; fun_prop
  have hl : Continuous (left p y) := by unfold left; fun_prop
  have hr : Continuous (right p y) := by unfold right; fun_prop
  have leftI : (∫ u in (-1:ℝ)..z, left p y u) = _ :=
    affine (p+h) ((p+h)*curve p-h*y) (-1) z
  have rightI : (∫ u in z..1, right p y u) = _ :=
    affine (-b) ((p+b)*y-b*curve p) z 1
  have eq : envelope p y z = ((∫ u in (-1:ℝ)..z, left p y u) + (∫ u in z..1, right p y u))/2 := by
    rw [leftI,rightI]; rfl
  change ((∫ u in (-1:ℝ)..1, f u)/2 ≤ _) ∧ (_ → (∫ u in (-1:ℝ)..1, f u)/2 = _)
  rw [eq, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-1) z) (hf.intervalIntegrable z 1)]
  constructor
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply add_le_add
    · apply intervalIntegral.integral_mono_on hz.1 (hf.intervalIntegrable _ _) (hl.intervalIntegrable _ _)
      intro u _
      exact (identity p y u hp).trans_le (min_le_left _ _)
    · apply intervalIntegral.integral_mono_on hz.2 (hf.intervalIntegrable _ _) (hr.intervalIntegrable _ _)
      intro u _
      exact (identity p y u hp).trans_le (min_le_right _ _)
  · intro hy
    have hpos : 0 ≤ p+1 := by linarith [hp.1]
    congr 2
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hz.1] at hu
      apply (identity p y u hp).trans
      apply min_eq_left
      unfold left right b h
      subst y
      nlinarith [mul_nonneg hpos (sub_nonneg.mpr hu.2)]
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hz.2] at hu
      apply (identity p y u hp).trans
      apply min_eq_right
      unfold left right b h
      subst y
      nlinarith [mul_nonneg hpos (sub_nonneg.mpr hu.1)]
theorem supportCut {p : ℝ} (hp : price p) : cut p ∈ Icc (-1:ℝ) 1 := by
  have h0 : 0 < p+1 := by linarith [hp.1]
  unfold cut b
  exact ⟨(le_div_iff h0).mpr (by linarith [hp.1]),(div_le_iff h0).mpr (by linarith)⟩
theorem unrestrictedBound {p : ℝ} (hp : price p) (y : ℝ) :
    Q p y ≤ p*curve p - h*(p+b)/(p+1) ∧
    Q p (bestStock p) = p*curve p - h*(p+b)/(p+1) := by
  have h0 : p+1 ≠ 0 := by linarith [hp.1]
  have alg (t : ℝ) : envelope p t (cut p) = p*curve p - h*(p+b)/(p+1) := by
    unfold envelope cut h b
    field_simp
    ring
  exact ⟨(splitQ p y _ hp (supportCut hp)).1.trans_eq (alg y),
    ((splitQ p (bestStock p) _ hp (supportCut hp)).2 rfl).trans (alg _)⟩
theorem legalStockBound {p y : ℝ} (hp : price p) (hy : 0 ≤ y) :
    Q p y ≤ -3/200 := by
  by_cases e : p < 1/25
  · have hz : (-curve p) ∈ Icc (-1:ℝ) 1 := by
      unfold curve; constructor <;> linarith [hp.1]
    apply (splitQ p y _ hp hz).1.trans
    have eq : envelope p y (-curve p) = -(b * curve p) - (p+1)*(1-curve p)^2/4 +
        (p+b-(p+1)*(1-curve p)/2)*y := by unfold envelope b h; ring
    rw [eq]
    have c : 1/2 ≤ curve p := by unfold curve; linarith
    have a : 27/100 ≤ 1-curve p := by unfold curve; linarith [hp.1]
    have e1 : p+b-(p+1)*(1-curve p)/2 ≤ 0 := by
      unfold b; nlinarith [hp.1]
    have e2 : (27/100:ℝ)^2 ≤ (1-curve p)^2 := by nlinarith
    have e3 : 0 ≤ p*(1-curve p)^2 := mul_nonneg (by linarith [hp.1]) (sq_nonneg _)
    unfold b at *
    nlinarith [mul_nonpos_of_nonpos_of_nonneg e1 hy]
  · apply (unrestrictedBound hp y).1.trans
    have pref : 0 < p+1 := by linarith [hp.1]
    have alg : (p*curve p + 3/200)*(p+1) - h*(p+b) =
        (p-1)^2*(51/10000 - (9597/40000)*p) := by unfold curve h b; ring
    have nonp : 51/10000 - (9597/40000)*p ≤ 0 := by linarith
    have eq := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (p-1)) nonp
    have tmp : p*curve p + 3/200 ≤ h*(p+b)/(p+1) := (le_div_iff pref).mpr (by linarith)
    linarith
theorem counter :
    (price 1 ∧ 0 < bestStock 1 ∧ bestStock 1 < 1 ∧ Q 1 (bestStock 1) = -3/200) ∧
    (∀ p y, price p → 0 ≤ y → Q p y ≤ -3/200) ∧
    (price (1/100) ∧ bestStock (1/100) < 0 ∧ -3/200 < Q (1/100) (bestStock (1/100))) ∧
    ¬ ∃ p y, price p ∧ 0 < y ∧ ∀ r z, price r → Q r z ≤ Q p y := by
  have good : price 1 := by norm_num [price]
  have lo : price (1/100) := by norm_num [price]
  have wins : -3/200 < Q (1/100) (bestStock (1/100)) := by
    rw [(unrestrictedBound lo 0).2]; norm_num [curve,h,b]
  refine ⟨⟨good, ?_, ?_, ?_⟩, fun p y hp hy => legalStockBound hp hy,
    ⟨lo,?_,wins⟩, ?_⟩
  · norm_num [bestStock,curve,cut,b]
  · norm_num [bestStock,curve,cut,b]
  · rw [(unrestrictedBound good 0).2]; norm_num [curve,h,b]
  · norm_num [bestStock,curve,cut,b]
  · rintro ⟨p,y,hp,hy,H⟩
    exact (not_lt_of_ge ((H _ _ lo).trans (legalStockBound hp hy.le))) wins
-- "single" maximizes over all real stocks, and "benchmark" requires
-- a positive stock at a price maximizing these unrestricted values.
theorem noManuscriptBenchmark :
    ¬ ∃ Y : ℝ → ℝ, (∀ p, price p → ∀ v, Q p v ≤ Q p (Y p)) ∧
      ∃ p, price p ∧ 0 < Y p ∧ ∀ r, price r → Q r (Y r) ≤ Q p (Y p) := by
  rintro ⟨Y,hy,p,hp,hpos,hm⟩
  exact counter.2.2.2 ⟨p,Y p,hp,hpos,fun r v hr => (hy r hr v).trans (hm r hr)⟩
def cdf (u : ℝ) := max 0 (min 1 ((u+1)/2))
def density (u : ℝ) : ℝ := if -1 ≤ u ∧ u ≤ 1 then 1/2 else 0
theorem dataChecks :
    StrictAnti curve ∧ (∀ p, price p → 0 < curve p ∧ curve p < 1 ∧
      -1 < cut p ∧ cut p < 1 ∧ cdf (cut p) = (p+b)/(p+b+h)) ∧
    (∀ x, 2/101 ≤ cdf x → cdf x ≤ 67/100 → density x = 1/2 ∧ HasDerivAt density 0 x) ∧
    (∫ u in (-1:ℝ)..1, u/2) = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p q e; unfold curve; linarith
  · intro p hp
    have hp1 : 0 < p+1 := by linarith [hp.1]
    have l : -1 < cut p := by unfold cut b; apply (lt_div_iff hp1).mpr; linarith [hp.1]
    have g : cut p < 1 := by unfold cut b; apply (div_lt_iff hp1).mpr; linarith
    refine ⟨by unfold curve; linarith [hp.2],by unfold curve; linarith [hp.1],l,g,?_⟩
    rw [cdf, min_eq_right (by linarith),max_eq_right (by linarith)]
    rw [show p+b+h = p+1 by unfold b h;ring]
    unfold cut
    field_simp
    ring
  · intro x lo hi
    have hx : -1 < x ∧ x < 1 := by
      unfold cdf at *
      constructor
      · by_contra! e
        have he : min 1 ((x+1)/2) ≤ 0 := min_le_of_right_le (by linarith)
        rw [max_eq_left he] at lo
        linarith
      · by_contra! e
        rw [min_eq_left (by linarith),max_eq_right (by norm_num)] at hi
        linarith
    refine ⟨if_pos ⟨hx.1.le,hx.2.le⟩,?_⟩
    apply (hasDerivAt_const x ((1:ℝ)/2)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact if_pos ⟨hu.1.le,hu.2.le⟩
  · rw [intervalIntegral.integral_div,integral_id];norm_num
theorem analyticInputs :
    (∀ p : ℝ, HasDerivAt curve (-(9597/40000:ℝ)) p) ∧
    (∀ p : ℝ, HasDerivAt (fun _ : ℝ => -(9597/40000:ℝ)) 0 p) ∧
    (∀ p, price p → curve 2 ≤ curve p ∧ curve p ≤ curve (1/100)) ∧
    (∀ p, price p → 2/101 ≤ (p+b)/(p+b+h) ∧ (p+b)/(p+b+h) ≤ 67/100) ∧
    (∀ u ∈ Icc (-1:ℝ) 1, (∫ _ in (-1:ℝ)..u, (1/2:ℝ)) = cdf u) ∧
    (∫ _ in (-1:ℝ)..1, (1/2:ℝ)) = 1 := by
  refine ⟨?_,fun p => hasDerivAt_const p _,?_,?_,?_,?_⟩
  · intro p
    simpa [curve] using (((hasDerivAt_id' p).const_mul (9597/40000:ℝ)).const_sub (28995/40000:ℝ))
  · intro p hp
    exact ⟨dataChecks.1.antitone hp.2,dataChecks.1.antitone hp.1⟩
  · intro p hp
    have e : 0 < p+b+h := by unfold b h;linarith [hp.1]
    rw [le_div_iff e,div_le_iff e]
    unfold b h
    constructor <;> linarith [hp.1,hp.2]
  · intro u hu
    rw [intervalIntegral.integral_const, smul_eq_mul,cdf, min_eq_right (by linarith [hu.2]),
      max_eq_right (by linarith [hu.1])]
    ring
  · rw [intervalIntegral.integral_const,smul_eq_mul];norm_num
theorem firstAction :
    price 1 ∧ 0 ≤ bestStock 1 ∧ bestStock 1 = 9899/20000 ∧
    (∀ p y, price p → 0 ≤ y → Q p y ≤ Q 1 (bestStock 1)) ∧
    ¬ ∃ Y : ℝ → ℝ, (∀ p, price p → ∀ v, Q p v ≤ Q p (Y p)) ∧
      ∃ p, price p ∧ 0 < Y p ∧ ∀ r, price r → Q r (Y r) ≤ Q p (Y p) := by
  refine ⟨counter.1.1,counter.1.2.1.le,?_,?_,noManuscriptBenchmark⟩
  · norm_num [bestStock,curve,cut,b]
  · intro p y hp hy
    rw [counter.1.2.2.2]
    exact legalStockBound hp hy
theorem curveRange :
    (∀ d ∈ Icc (curve 2) (curve (1/100)), ∃! p, price p ∧ curve p = d) ∧
    (1/100:ℝ) < 1 ∧ (1:ℝ) < 2 ∧
    bestStock (1/100) = -96119797/404000000 ∧
    Q (1/100) (bestStock (1/100)) = -500119797/40400000000 := by
  refine ⟨?_,by norm_num,by norm_num,by norm_num [bestStock,curve,cut,b],?_⟩
  · intro d hd
    refine ⟨(28995-40000*d)/9597, ⟨?_,?_⟩, ?_⟩
    · rcases hd with ⟨lo,hi⟩
      unfold curve at lo hi
      constructor <;> linarith
    · unfold curve; ring
    · intro p hp
      have e := hp.2
      unfold curve at e
      linarith
  · rw [(unrestrictedBound (show price (1/100) by norm_num [price]) 0).2]
    norm_num [curve,h,b]
-- A policy on all first-period inventory histories, not only the realized one.
def stockRule (v : ℝ) := max v (9899/20000)
theorem implementable :
    Measurable stockRule ∧ (∀ v, v ≤ stockRule v) ∧
    Q 1 (stockRule 0) = -3/200 ∧
    (∀ p y, price p → 0 ≤ y → 0 ≤ Q 1 (stockRule 0) - Q p y) ∧
    ¬ ∃ G : ℝ → ℝ, (∀ p, price p → ∃ y, G p = Q p y ∧ ∀ v, Q p v ≤ G p) ∧
        ∃ p y, price p ∧ 0 < y ∧ Q p y = G p ∧ ∀ r, price r → G r ≤ G p := by
  have he : stockRule 0 = bestStock 1 := by rw [firstAction.2.2.1];norm_num [stockRule]
  refine ⟨(continuous_id.max (continuous_const (y := (9899/20000:ℝ)))).measurable,
    fun v => le_max_left _ _, by rw [he,counter.1.2.2.2], ?_, ?_⟩
  · intro p y hp hy
    rw [he]
    exact sub_nonneg.mpr (firstAction.2.2.2.1 p y hp hy)
  · rintro ⟨G,valid,p,y,hp,hy,eq,hmax⟩
    have low := counter.2.2.1
    obtain ⟨_,_,opt⟩ := valid (1/100) low.1
    exact (not_lt_of_ge (((opt _).trans (hmax _ low.1)).trans
      (eq.symm.trans_le (legalStockBound hp hy.le)))) low.2.2
#print axioms curveRange
#print axioms implementable
#print axioms firstAction
#print axioms analyticInputs
#print axioms dataChecks
#print axioms counter
#print axioms noManuscriptBenchmark
end
end BenchmarkWitness
