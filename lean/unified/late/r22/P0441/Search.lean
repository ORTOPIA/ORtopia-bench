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