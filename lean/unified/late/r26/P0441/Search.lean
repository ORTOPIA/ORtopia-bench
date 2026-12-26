import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators
noncomputable section
open Classical
set_option maxRecDepth 4500

namespace Subsidy
structure Input where
  L : ℝ
  H : ℝ
  budget : ℝ
  cost : ℝ
  A : ℝ
  B : ℝ
-- data, family, demand, uniformLaw
def U (d : Input) (t : ℝ) := d.A-d.B*t
def family (d : Input) := 0 ≤ d.budget ∧ 0 < d.cost ∧ d.cost < d.L ∧ d.L ≤ d.H ∧
  0 < d.B ∧ d.B*d.H < d.A
def cdf (d : Input) (t x : ℝ) := if x ≤ 0 then 0 else if x < U d t then x/U d t else 1
def inverse (d : Input) (t θ : ℝ) := U d t * (1-θ)
-- realized, expectations, uniformSales
def realized (y demand : ℝ) := min y demand
def uniformSales (d : Input) (t y : ℝ) :=
  if y < U d t then y - y^2/(2*U d t) else U d t/2
def profit (d : Input) (s : ℝ → ℝ → ℝ) (a t y : ℝ) := t * s t y - (d.cost-a)*y
-- globalResponse, selection, timing, payment, budget, consumption
def permitted (d : Input) (p q : ℝ) := d.L ≤ p ∧ p ≤ d.H ∧ 0 ≤ q
def maximal (d : Input) (s : ℝ → ℝ → ℝ) (a t y : ℝ) :=
  permitted d t y ∧ ∀ p q, permitted d p q → profit d s a p q ≤ profit d s a t y
def selected (d : Input) (s : ℝ → ℝ → ℝ) (a t y : ℝ) :=
  maximal d s a t y ∧ ∀ p q, maximal d s a p q → t < p ∨ (t=p ∧ y≤q)
def funded (d : Input) (s : ℝ → ℝ → ℝ) (a t y : ℝ) :=
  0 ≤ a ∧ selected d s a t y ∧ a*y ≤ d.budget
def consumption (d : Input) (s : ℝ → ℝ → ℝ) (v : ℝ) :=
  ∃ a t y, funded d s a t y ∧ s t y = v
-- tail and fullCost are consequences stated for the uniform family.
theorem tail (d : Input) (t y a : ℝ) (h : U d t ≤ y) :
    profit d (uniformSales d) a t y = t*(U d t/2) + (a-d.cost)*y := by
  rw [profit,uniformSales,if_neg (not_lt.mpr h)]
  ring
def sample : Input := ⟨2,2,0,1,4,1⟩
def pointMass (t y : ℝ) := realized y (U sample t)
def LawTest (s : ℝ → ℝ → ℝ) (q : ℝ) :=
  0 < q ∧ 0 < profit sample s 0 2 q ∧
  ∀ y, 0 ≤ y → profit sample s 0 2 y ≤ profit sample s 0 2 q ∧
    (profit sample s 0 2 q ≤ profit sample s 0 2 y → y = q)
theorem classification {s q} (h : LawTest s q) (v : ℝ) :
    consumption sample s v ↔ s 2 q = v := by
  have price {p y} (hp : permitted sample p y) : p = 2 := le_antisymm hp.2.1 hp.1
  have pr : permitted sample 2 q := ⟨le_rfl,le_rfl,h.1.le⟩
  constructor
  · rintro ⟨a,t,y,⟨ha,⟨⟨ht,hmax⟩,_⟩,hb⟩,hv⟩
    have et := price ht
    subst t
    have hy := ht.2.2
    have bound := hmax 2 q pr
    change a*y ≤ 0 at hb
    have H := h.2.2 y hy
    have he : y = q := by
      apply H.2
      unfold profit at bound ⊢
      nlinarith [mul_nonneg ha h.1.le]
    rwa [←he]
  · intro hv
    refine ⟨0,2,q,⟨le_rfl,⟨⟨pr,?_⟩,?_⟩,by simp [sample]⟩,hv⟩
    · intro p z hp
      rw [price hp]
      exact (h.2.2 z hp.2.2).1
    · intro p z hz
      have ez := price hz.1
      subst p
      exact Or.inr ⟨rfl, (le_of_eq ((h.2.2 z hz.1.2.2).2 (hz.2 2 q pr)).symm)⟩
theorem atom : LawTest pointMass 2 := by
  norm_num [LawTest,pointMass,realized,U,sample,profit]
  intro y _
  rw [min_def]
  split <;> constructor <;> intros <;> linarith
theorem uniform : LawTest (uniformSales sample) 1 := by
  norm_num [LawTest,uniformSales,U,sample,profit]
  intro y hy
  split
  · constructor
    · nlinarith [sq_nonneg (y-1)]
    · intro he
      have hz : (y-1)^2 = 0 := by nlinarith [sq_nonneg (y-1)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · constructor <;> intros <;> linarith
theorem closureBoundary :
    family sample ∧ (∀ v, consumption sample pointMass v ↔ v = 2) ∧
    (∀ v, consumption sample (uniformSales sample) v ↔ v = 3/4) := by
  refine ⟨by norm_num [family,sample],?_,?_⟩
  · intro v
    rw [classification atom]
    norm_num [pointMass,realized,U,sample,eq_comm]
  · intro v
    rw [classification uniform]
    norm_num [uniformSales,U,sample,eq_comm]
#print axioms closureBoundary

-- A bounded non-degenerate distribution: P(D=2)=1/3, P(D=0)=2/3.
-- The same price, unit cost and zero budget are kept for every candidate
-- encoding of the distribution. Neither a change in A nor B can repair it.
def twoPoint (_ y : ℝ) := min y 2 / 3 + 2 * min y 0 / 3
theorem twoPointProfit (y : ℝ) (h : 0 ≤ y) :
    profit sample twoPoint 0 2 y ≤ -y/3 := by
  unfold profit twoPoint
  rw [min_eq_right h]
  change 2 * _ - ((1:ℝ)-0)*y ≤ _
  linarith [min_le_left y (2:ℝ)]
theorem onlyZero (v : ℝ) : consumption sample twoPoint v ↔ v=0 := by
  have pr : permitted sample 2 0 := ⟨le_rfl,le_rfl,le_rfl⟩
  have price {p y} (hp : permitted sample p y) : p = 2 := le_antisymm hp.2.1 hp.1
  have z : profit sample twoPoint 0 2 0 = 0 := by norm_num [profit,twoPoint,sample]
  constructor
  · rintro ⟨a,t,y,⟨_,⟨⟨ht,hmax⟩,_⟩,hb⟩,hv⟩
    have et := price ht
    subst t
    have hy := ht.2.2
    have bound := hmax 2 0 pr
    change a*y ≤ 0 at hb
    have th := twoPointProfit y hy
    have zy : y = 0 := by
      unfold profit at th bound
      norm_num [twoPoint] at th bound
      nlinarith
    rw [←hv,zy]
    norm_num [twoPoint]
  · intro hv
    refine ⟨0,2,0,⟨le_rfl,⟨⟨pr,?_⟩,?_⟩,by norm_num [sample]⟩,?_⟩
    · intro p y hp
      rw [price hp,z]
      exact (twoPointProfit y hp.2.2).trans (by linarith [hp.2.2])
    · intro p y hp
      exact Or.inr ⟨(price hp.1).symm,hp.1.2.2⟩
    · norm_num [hv,twoPoint]
def recode (A B : ℝ) : Input := ⟨2,2,0,1,A,B⟩
theorem positiveAnyUniform (A B v : ℝ) (f : family (recode A B))
    (h : consumption (recode A B) (uniformSales (recode A B)) v) : 0 < v := by
  let d := recode A B
  have hp : 0 < U d 2 := sub_pos.mpr f.2.2.2.2.2
  obtain ⟨a,t,y,⟨ha,⟨⟨ht,hmax⟩,_⟩,hb⟩,hv⟩ := h
  have et : t=2 := le_antisymm ht.2.1 ht.1
  subst t
  have hy := ht.2.2
  change a*y ≤ 0 at hb
  have bound := hmax 2 (U d 2/2) ⟨le_rfl,le_rfl,by linarith⟩
  have s : uniformSales d 2 (U d 2/2) = 3*U d 2/8 := by
    rw [uniformSales, if_pos (show U d 2/2 < U d 2 by linarith)]
    have hn : 2*U d 2 ≠ 0 := by positivity
    have e : (U d 2/2)^2/(2*U d 2)=U d 2/8 := by
      apply (div_eq_iff hn).mpr
      ring
    rw [e]
    ring
  change 2 * uniformSales d 2 (U d 2/2) - (1-a)*(U d 2/2) ≤
    2 * uniformSales d 2 y - (1-a)*y at bound
  change uniformSales d 2 y = v at hv
  rw [s,hv] at bound
  nlinarith [mul_nonneg ha hp.le]
theorem noUniformEncoding :
    (∀ v, consumption sample twoPoint v ↔ v=0) ∧
    (∀ A B, family (recode A B) →
      ¬ ∃ v, consumption sample twoPoint v ∧
        consumption (recode A B) (uniformSales (recode A B)) v) := by
  refine ⟨onlyZero,?_⟩
  rintro A B f ⟨v,h,h'⟩
  exact (ne_of_gt (positiveAnyUniform _ _ _ f h')) ((onlyZero v).mp h)
theorem noFullSale (d : Input) : uniformSales d 2 2 < 2 := by
  unfold uniformSales
  split
  · rename_i h
    exact sub_lt_self _ (div_pos (by norm_num) (by linarith))
  · linarith
#print axioms noUniformEncoding
#print axioms noFullSale
end Subsidy
end

namespace GeneralSubsidy
open Subsidy MeasureTheory Filter
noncomputable section
abbrev Law := ℝ → Measure ℝ
def lawful (d : Input) (μ : Law) :=
  0 ≤ d.budget ∧ d.L ≤ d.H ∧ ∀ t, d.L ≤ t → t ≤ d.H →
    IsProbabilityMeasure (μ t) ∧ ∃ U : ℝ, 0 ≤ U ∧ ∀ᵐ x ∂μ t, 0 ≤ x ∧ x ≤ U
def sales (μ : Law) (t q : ℝ) := ∫ x, min q x ∂μ t
def net (d : Input) (μ : Law) (a t q : ℝ) :=
  ∫ x, (t * min q x - d.cost*q + a*q) ∂μ t
def optimum (d : Input) (μ : Law) (a t q : ℝ) :=
  permitted d t q ∧ ∀ p y, permitted d p y → net d μ a p y ≤ net d μ a t q
def trueResult (d : Input) (μ : Law) (v : ℝ) :=
  ∃ a t q, 0≤a ∧ a*q≤d.budget ∧ optimum d μ a t q ∧
    (∀ p y, optimum d μ a p y → t≤p) ∧ (∀ y, optimum d μ a t y → q≤y) ∧ sales μ t q=v
theorem expected (d : Input) (μ : Law) (h : lawful d μ) (a t q : ℝ) (hp : permitted d t q) :
    net d μ a t q = profit d (sales μ) a t q := by
  obtain ⟨hm,U,_,hU⟩ := h.2.2 t hp.1 hp.2.1
  letI : IsProbabilityMeasure (μ t) := hm
  have hi : Integrable (fun x : ℝ => min q x) (μ t) := by
    apply (integrable_const q).mono'
    · exact (continuous_const.min continuous_id).aestronglyMeasurable
    · filter_upwards [hU] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min hp.2.2 hx.1)]
      exact min_le_left _ _
  have ih : Integrable (fun x : ℝ => t*min q x-d.cost*q) (μ t) := (hi.const_mul t).sub (integrable_const _)
  have sm : (∫ x, t * min q x ∂μ t) = t*(∫ x, min q x ∂μ t) := by
    exact integral_smul t (fun x : ℝ => min q x)
  unfold net profit sales
  rw [integral_add ih (integrable_const (a*q)),
      integral_sub (hi.const_mul t) (integrable_const (d.cost*q)),sm]
  simp
  <;> ring
theorem optEq (d : Input) (μ : Law) (h : lawful d μ) (a t q : ℝ) :
    optimum d μ a t q ↔ maximal d (sales μ) a t q := by
  unfold optimum maximal
  apply and_congr_right
  intro hq
  rw [expected d μ h _ _ _ hq]
  exact forall_congr' fun p => forall_congr' fun y => imp_congr_right fun hy => by
    rw [expected d μ h _ _ _ hy]
theorem objective (d : Input) (μ : Law) (h : lawful d μ) (v : ℝ) :
    trueResult d μ v ↔ consumption d (sales μ) v := by
  unfold trueResult consumption funded selected
  simp only [optEq d μ h]
  constructor
  · rintro ⟨a,t,q,ha,hb,ho,ht,hq,hv⟩
    refine ⟨a,t,q,⟨ha,⟨ho,?_⟩,hb⟩,hv⟩
    intro p y hp
    rcases (ht p y hp).lt_or_eq with lt|eq
    · exact Or.inl lt
    · subst p
      exact Or.inr ⟨rfl,hq _ hp⟩
  · rintro ⟨a,t,q,⟨ha,⟨ho,hl⟩,hb⟩,hv⟩
    refine ⟨a,t,q,ha,hb,ho,?_,?_,hv⟩
    · intro p y hp
      rcases hl p y hp with lt|eq
      · exact lt.le
      · exact eq.1.le
    · intro y hy
      exact ((hl _ _ hy).resolve_left (lt_irrefl _)).2
theorem noOverpay (d : Input) (μ : Law) (h : lawful d μ) (a t q : ℝ) (ha : d.cost<a) :
    ¬ maximal d (sales μ) a t q := by
  rintro ⟨ok,top⟩
  obtain ⟨_,U,h0,b⟩ := h.2.2 t ok.1 ok.2.1
  let f := profit d (sales μ) a t q
  let z := max U ((f-t*(∫ x, x ∂μ t))/(a-d.cost))+1
  have hu : U ≤ z := by dsimp only [z]; linarith [le_max_left U ((f-t*(∫ x, x ∂μ t))/(a-d.cost))]
  have e : sales μ t z = ∫ x, x ∂μ t := by
    apply integral_congr_ae
    filter_upwards [b] with x hx
    exact min_eq_right (hx.2.trans hu)
  have c : f-t*(∫ x, x ∂μ t) < z*(a-d.cost) := by
    apply (div_lt_iff (sub_pos.mpr ha)).mp
    dsimp only [z]
    linarith [le_max_right U ((f-t*(∫ x, x ∂μ t))/(a-d.cost))]
  have g : t*sales μ t z-(d.cost-a)*z ≤ f := top t z ⟨ok.1,ok.2.1,h0.trans hu⟩
  rw [e] at g
  linarith
#print axioms objective
#print axioms noOverpay
end
end GeneralSubsidy
namespace GeneralSubsidy
open Subsidy MeasureTheory
noncomputable section
def characteristics (μ : Law) (t x : ℝ) :=
  ((μ t (Set.Iic x)).toReal, (μ t (Set.Ioi x)).toReal, ∫ y, y ∂μ t)
theorem inverseTail (d : Input) (t θ : ℝ) (hu : 0<U d t) (lo : 0≤θ) (hi : θ≤1) :
    1-cdf d t (inverse d t θ)=θ := by
  by_cases eq : θ=1
  · simp [cdf,inverse,eq]
  by_cases z : θ=0
  · simp [cdf,inverse,z,not_le.mpr hu]
  have hp : 0<inverse d t θ := mul_pos hu (sub_pos.mpr (lt_of_le_of_ne hi eq))
  have hb : inverse d t θ<U d t := by
    unfold inverse
    nlinarith [mul_pos hu (lt_of_le_of_ne lo (Ne.symm z))]
  rw [cdf,if_neg (not_le.mpr hp),if_pos hb]
  have r : inverse d t θ/U d t = 1-θ := (div_eq_iff (ne_of_gt hu)).mpr (mul_comm _ _)
  rw [r]
  ring
-- At full subsidy every quantity below the demand cap is strictly worse.
theorem saturation (d : Input) (t y : ℝ) (p : 0<t) (hu : 0<U d t) :
    profit d (uniformSales d) d.cost t y ≤ t*(U d t/2) ∧
    (profit d (uniformSales d) d.cost t y = t*(U d t/2) ↔ U d t≤y) := by
  by_cases b : U d t≤y
  · rw [tail d t y d.cost b]
    simp [b]
  have hy := lt_of_not_ge b
  have h : uniformSales d t y < U d t/2 := by
    rw [uniformSales,if_pos hy,sub_lt_comm]
    apply (lt_div_iff (by positivity : 0<2*U d t)).mpr
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hy.ne)]
  have less : profit d (uniformSales d) d.cost t y < t*(U d t/2) := by
    simpa [profit] using mul_lt_mul_of_pos_left h p
  exact ⟨less.le,⟨fun e => False.elim (less.ne e),fun e => False.elim (b e)⟩⟩
theorem leastQuantity (d : Input) (h : family d) (t y : ℝ)
    (s : selected d (uniformSales d) d.cost t y) : y=U d t := by
  obtain ⟨⟨ht,top⟩,tie⟩ := s
  have pos := h.2.1.trans_le (h.2.2.1.le.trans ht.1)
  have hu : 0<U d t := sub_pos.mpr ((mul_le_mul_of_nonneg_left ht.2.1 h.2.2.2.2.1.le).trans_lt h.2.2.2.2.2)
  have ok : permitted d t (U d t) := ⟨ht.1,ht.2.1,hu.le⟩
  have val := (saturation d t _ pos hu).2.mpr (le_refl (U d t))
  have eq := le_antisymm (saturation d t y pos hu).1 (val.symm.trans_le (top _ _ ok))
  have m : maximal d (uniformSales d) d.cost t (U d t) :=
    ⟨ok,fun v z f => (top v z f).trans_eq (eq.trans val.symm)⟩
  exact le_antisymm ((tie _ _ m).resolve_left (lt_irrefl _)).2 ((saturation d t y pos hu).2.mp eq)
#print axioms inverseTail
#print axioms leastQuantity
end
end GeneralSubsidy

namespace Sponsor26
open Subsidy GeneralSubsidy Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000

-- Retain actual choices, not just the scalar supremum. Compare the primary
-- expected-profit rule with the manuscript's single lexicographic test.
def primary (d : Input) (μ : Law) (a t y : ℝ) :=
  0 ≤ a ∧ a*y ≤ d.budget ∧ optimum d μ a t y ∧
   (∀ p q, optimum d μ a p q → t ≤ p) ∧
   ∀ q, optimum d μ a t q → y ≤ q

theorem sameControls (d : Input) (μ : Law) (h : lawful d μ) (a t y : ℝ) :
    primary d μ a t y ↔ funded d (sales μ) a t y := by
  unfold primary funded selected
  simp only [optEq d μ h]
  constructor
  · rintro ⟨ha,hb,ho,ht,hq⟩
    refine ⟨ha,⟨ho,?_⟩,hb⟩
    intro p q hp
    rcases (ht p q hp).lt_or_eq with lt|eq
    · exact Or.inl lt
    · subst p; exact Or.inr ⟨rfl,hq _ hp⟩
  · rintro ⟨ha,⟨ho,hl⟩,hb⟩
    refine ⟨ha,hb,ho,?_,?_⟩
    · intro p q hp
      exact (hl p q hp).elim (fun v => v.le) (fun v => v.1.le)
    · intro q hq
      exact ((hl t q hq).resolve_left (lt_irrefl _)).2

theorem sponsor (d : Input) (μ : Law) (h : lawful d μ) (a t y : ℝ) :
    (primary d μ a t y ∧ ∀ b p q, primary d μ b p q → sales μ p q ≤ sales μ t y) ↔
    (funded d (sales μ) a t y ∧ ∀ v, consumption d (sales μ) v → v ≤ sales μ t y) := by
  simp only [sameControls d μ h]
  constructor
  · rintro ⟨f,m⟩
    refine ⟨f,?_⟩
    rintro _ ⟨b,p,q,g,rfl⟩
    exact m b p q g
  · rintro ⟨f,m⟩
    exact ⟨f,fun b p q g => m _ ⟨b,p,q,g,rfl⟩⟩

-- Full-cost, including a singleton price interval and the endpoint cases.
def vertex (d : Input) := d.A / (2*d.B)
def price (d : Input) := min d.H (max d.L (vertex d))
theorem range (d : Input) (h : family d) : price d ∈ Icc d.L d.H :=
  ⟨le_min h.2.2.2.1 (le_max_left _ _),min_le_left _ _⟩

theorem shape (d : Input) (h : family d) (p : ℝ) (hp : p ∈ Icc d.L d.H) :
    0 < p ∧ 0 < U d p :=
  ⟨h.2.1.trans (h.2.2.1.trans_le hp.1),
    sub_pos.mpr ((mul_le_mul_of_nonneg_left hp.2 h.2.2.2.2.1.le).trans_lt h.2.2.2.2.2)⟩

theorem bestMean (d : Input) (h : family d) (p : ℝ) (hp : p ∈ Icc d.L d.H)
    (hne : p ≠ price d) :
    p * (U d p / 2) < price d * (U d (price d) / 2) := by
  have b := h.2.2.2.2.1
  have ha : d.A = vertex d * (2*d.B) := by
    unfold vertex
    rw [div_mul_cancel₀ _ (by positivity : 2*d.B ≠ 0)]
  have s : (price d - p)*(2*vertex d-price d-p) > 0 := by
    rcases lt_or_gt_of_ne hne with hl|hg
    · have hc : price d ≤ vertex d := by
        have hm : d.L < max d.L (vertex d) :=
          hp.1.trans_lt (hl.trans_le (min_le_right _ _))
        have hh : d.L ≤ vertex d := by
          by_contra! hn
          rw [max_eq_left hn.le] at hm
          exact lt_irrefl _ hm
        exact (min_le_right _ _).trans (max_eq_right hh).le
      exact mul_pos (by linarith) (by linarith)
    · have hc : vertex d ≤ price d := by
        have hm : price d < d.H := hg.trans_le hp.2
        have hh : max d.L (vertex d) ≤ d.H := by
          by_contra! hn
          rw [price,min_eq_left hn.le] at hm
          exact lt_irrefl _ hm
        exact (le_max_right _ _).trans (min_eq_right hh).ge
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  unfold U
  rw [ha]
  nlinarith [mul_pos b s]

theorem fullPrice (d : Input) (h : family d) (t y : ℝ) :
    selected d (uniformSales d) d.cost t y ↔ t = price d ∧ y = U d t := by
  let r := price d
  have hr := range d h
  obtain ⟨pr,ur⟩ := shape d h r hr
  have ok : permitted d r (U d r) := ⟨hr.1,hr.2,ur.le⟩
  have vr := (saturation d r (U d r) pr ur).2.mpr le_rfl
  have strict (p q : ℝ) (hp : permitted d p q) (ne : p ≠ r) :
      profit d (uniformSales d) d.cost p q < profit d (uniformSales d) d.cost r (U d r) := by
    have hz : p ∈ Icc d.L d.H := ⟨hp.1,hp.2.1⟩
    obtain ⟨pp,up⟩ := shape d h p hz
    exact (saturation d p q pp up).1.trans_lt ((bestMean d h p hz ne).trans_eq vr.symm)
  constructor
  · intro s
    refine ⟨?_,leastQuantity d h _ _ s⟩
    by_contra he
    exact (strict t y s.1.1 he).not_le (s.1.2 _ _ ok)
  · rintro ⟨ht,hy⟩
    subst y; subst t
    refine ⟨⟨ok,?_⟩,?_⟩
    · intro p q hp
      by_cases he : p=r
      · subst p; exact (saturation d r q pr ur).1.trans_eq vr.symm
      · exact (strict p q hp he).le
    · intro p q hp
      have eq : p=r := by
        by_contra ne
        exact (strict p q hp.1 ne).not_le (hp.2 _ _ ok)
      subst p
      exact Or.inr ⟨rfl,(saturation d r q pr ur).2.mp
        (le_antisymm (saturation d r q pr ur).1 (vr.symm.trans_le (hp.2 _ _ ok)))⟩
#print axioms sameControls
#print axioms sponsor
#print axioms bestMean
#print axioms fullPrice
end
end Sponsor26

namespace Sponsor26
open Subsidy GeneralSubsidy Set
noncomputable section
set_option maxHeartbeats 2500000

def space (d : Input) : Set (ℝ × ℝ) := Icc d.L d.H ×ˢ Icc 0 (U d d.L)
def pay (d : Input) (a : ℝ) (z : ℝ × ℝ) :=
   profit d (uniformSales d) a z.1 z.2

def cap (d : Input) (z : ℝ × ℝ) := max (U d d.H) (U d z.1)
def clipped (d : Input) (z : ℝ × ℝ) := min z.2 (cap d z)
def chart (d : Input) (a : ℝ) (z : ℝ × ℝ) :=
  z.1 * (clipped d z - (clipped d z)^2 / (2*cap d z)) - (d.cost-a)*z.2

theorem contPay (d : Input) (h : family d) (a : ℝ) : Continuous (chart d a) := by
  have cr : Continuous (cap d) :=
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_fst))
  have cq : Continuous (clipped d) := continuous_snd.min cr
  have hn (z : ℝ × ℝ) : 2*cap d z ≠ 0 := by
    have hu := (shape d h d.H ⟨h.2.2.2.1,le_rfl⟩).2
    exact (mul_pos (by norm_num : (0:ℝ)<2) (hu.trans_le (le_max_left _ _))).ne'
  exact (continuous_fst.mul (cq.sub
      ((cq.pow 2).div (continuous_const.mul cr) hn))).sub
        (continuous_const.mul continuous_snd)

theorem coincide (d : Input) (h : family d) (a : ℝ) (z : ℝ × ℝ) (hz : z ∈ space d) :
    chart d a z = pay d a z := by
  have hu := (shape d h _ hz.1).2
  have eq : U d d.H ≤ U d z.1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hz.1.2 h.2.2.2.2.1.le) _
  dsimp only [chart,clipped,cap,pay,profit,uniformSales]
  rw [max_eq_right eq]
  split
  · rename_i hl
    rw [min_eq_left hl.le]
  · rename_i hg
    rw [min_eq_right (le_of_not_gt hg)]
    field_simp
    <;> ring

theorem boundQuantity (d : Input) (h : family d) (a : ℝ) (ha : a ≤ d.cost)
    (p q : ℝ) (hp : permitted d p q) :
    ∃ y, (p,y) ∈ space d ∧ y ≤ q ∧ profit d (uniformSales d) a p q ≤
       profit d (uniformSales d) a p y := by
  have hu := (shape d h p ⟨hp.1,hp.2.1⟩).2
  have hl : U d p ≤ U d d.L := sub_le_sub_left (mul_le_mul_of_nonneg_left hp.1 h.2.2.2.2.1.le) _
  rcases le_total q (U d p) with he|he
  · exact ⟨q,⟨⟨hp.1,hp.2.1⟩,hp.2.2,he.trans hl⟩,le_rfl,le_rfl⟩
  · refine ⟨U d p,⟨⟨hp.1,hp.2.1⟩,hu.le,hl⟩,he,?_⟩
    rw [tail d p q a he,tail d p _ a le_rfl]
    exact add_le_add_left (mul_le_mul_of_nonpos_left he (sub_nonpos.mpr ha)) _

theorem responseExists (d : Input) (h : family d) (a : ℝ) (ha : a ≤ d.cost) :
    ∃ t y, selected d (uniformSales d) a t y := by
  have hc : IsCompact (space d) := isCompact_Icc.prod isCompact_Icc
  have he : (space d).Nonempty := by
    have hL : d.L ∈ Icc d.L d.H := ⟨le_rfl,h.2.2.2.1⟩
    exact ⟨(d.L,0),hL,le_rfl,(shape d h _ hL).2.le⟩
  obtain ⟨w,hw,hmax⟩ := hc.exists_isMaxOn he (contPay d h a).continuousOn
  let O := {z ∈ space d | chart d a w ≤ chart d a z}
  have co : IsCompact O := hc.inter_right (isClosed_le continuous_const (contPay d h a))
  obtain ⟨x,hx,hprice⟩ := co.exists_isMinOn (show O.Nonempty from ⟨w,hw,le_rfl⟩) continuous_fst.continuousOn
  let L := {z ∈ O | z.1 = x.1}
  have cl : IsCompact L := co.inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨y,hy,hqty⟩ := cl.exists_isMinOn (show L.Nonempty from ⟨x,hx,rfl⟩) continuous_snd.continuousOn
  have hyok : permitted d y.1 y.2 := ⟨hy.1.1.1.1,hy.1.1.1.2,hy.1.1.2.1⟩
  refine ⟨y.1,y.2,⟨hyok,?_⟩,?_⟩
  · intro p q hp
    obtain ⟨b,hb,_,hm⟩ := boundQuantity d h a ha p q hp
    have H : chart d a (p,b) ≤ chart d a y := (show chart d a (p,b) ≤ chart d a w from hmax hb).trans hy.1.2
    rw [coincide d h a _ hb,coincide d h a _ hy.1.1] at H
    exact hm.trans H
  · intro p q hm
    obtain ⟨b,hb,hq,hv⟩ := boundQuantity d h a ha p q hm.1
    have ho : (p,b) ∈ O := by
      refine ⟨hb,hy.1.2.trans ?_⟩
      rw [coincide d h a _ hy.1.1,coincide d h a _ hb]
      exact (hm.2 _ _ hyok).trans hv
    have lt : x.1 ≤ p := hprice ho
    rcases lt.lt_or_eq with e|e
    · exact Or.inl (hy.2.trans_lt e)
    · exact Or.inr ⟨hy.2.trans e,(show y.2 ≤ b from hqty (show (p,b) ∈ L from ⟨ho,e.symm⟩)).trans hq⟩

theorem allSubsidies (d : Input) (h : family d) (a : ℝ) (ha : 0 ≤ a) :
    (∃ t y, selected d (uniformSales d) a t y) ↔ 0 ≤ a ∧ a ≤ d.cost := by
  refine ⟨?_,fun b => responseExists d h a b.2⟩
  rintro ⟨t,y,⟨hy,hm⟩,_⟩
  refine ⟨ha,?_⟩
  by_contra! hl
  let z := max y (U d t)+1
  have hz : y < z := by dsimp only [z]; linarith [le_max_left y (U d t)]
  have hu : U d t ≤ z := by dsimp only [z]; linarith [le_max_right y (U d t)]
  have tpos := (shape d h t ⟨hy.1,hy.2.1⟩)
  have upper := (saturation d t y tpos.1 tpos.2).1
  have htop := hm t z ⟨hy.1,hy.2.1,hy.2.2.trans hz.le⟩
  rw [tail d t z a hu] at htop
  unfold profit at upper htop
  rw [sub_self,zero_mul,sub_zero] at upper
  have hv : t * uniformSales d t y - (d.cost - a) * y < t * (U d t / 2) + (a-d.cost)*z := by
    rw [show t * uniformSales d t y - (d.cost-a)*y = t * uniformSales d t y + (a-d.cost)*y by ring]
    exact add_lt_add_of_le_of_lt upper (mul_lt_mul_of_pos_left hz (sub_pos.mpr hl))
  exact hv.not_le htop
#print axioms contPay
#print axioms coincide
#print axioms responseExists
#print axioms allSubsidies
end
end Sponsor26