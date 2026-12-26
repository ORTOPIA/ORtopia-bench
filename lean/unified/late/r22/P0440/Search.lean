import Mathlib.Analysis.SpecialFunctions.Integrals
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

namespace Trade
structure Terms where
  K : ℝ
  U : ℝ
  c : ℝ
  bk : ℝ
  tr : ℝ
structure Order where
  q : ℝ
  x : ℝ
  y : ℝ
  b : ℝ
  t : ℝ
-- data, law, recovery, marginal, contracts, alternatives, followerProfit, bestResponse
def allowed (d : Terms) := 0<d.K ∧ 0<d.U ∧ 0<d.c ∧ d.c≤1 ∧
  0≤d.bk ∧ d.bk≤1 ∧ 0≤d.tr ∧ d.tr≤1
def contract (d : Terms) (u v : ℝ) := d.c ≤ u ∧ u ≤ v ∧ v ≤ 1
def surv (d : Terms) (x : ℝ) := 1 - min 1 (max 0 (x/d.U))
def R (d : Terms) (x : ℝ) := min x d.U - (1+d.bk)*(min x d.U)^2/(2*d.U)
def m (d : Terms) (x : ℝ) := 1-(1+d.bk)*x/d.U
def C (d : Terms) (x : ℝ) := (d.K+R d x)/m d x-x
def alternative (d : Terms) (u v : ℝ) (a : Order) :=
  0≤a.q ∧ 0≤a.x ∧ a.x≤a.q ∧ a.y=a.q-a.x ∧ 0≤a.b ∧ a.t=a.b+v*a.y ∧
  ((u*a.x<d.K ∧ a.y=0 ∧ a.b=0) ∨ (u*a.x≥d.K ∧ u*a.x-d.K=R d a.b))
def primitive (d : Terms) (x : ℝ) := min x d.U - (min x d.U)^2/(2*d.U)
def ret (d : Terms) (u : ℝ) (a : Order) :=
  if u*a.x<d.K then primitive d a.q-u*a.q else primitive d a.q-primitive d a.t-d.K
def best (d : Terms) (u v : ℝ) (a : Order) :=
  alternative d u v a ∧ ∀ z, alternative d u v z → ret d u z ≤ ret d u a
-- bounds, switch, resFree, resBank, resTrade, labels as disjunction, ties, leaderProfit, unitPrice
def b₀ (d : Terms) (u v : ℝ) := d.U*(1-u/v)/(1+d.bk)
def N (d : Terms) (u : ℝ) := d.U*u*(1-u)
def H (d : Terms) (u v : ℝ) := u*(d.U*(1-v)+v*b₀ d u v)-R d (b₀ d u v)
def labels (d : Terms) (u v : ℝ) (a : Order) :=
  a.b ≤ a.t ∧ a.t ≤ a.q ∧ a.q ≤ d.U ∧ (1+d.bk)*a.b ≤ d.U ∧ H d u v ≤ N d u ∧
  ((d.K ≥ N d u ∧ a.q=d.U*(1-u) ∧ a.x=a.q ∧ a.b=0 ∧ a.t=0 ∧ u*a.q≤d.K) ∨
   (H d u v ≤ d.K ∧ d.K ≤ N d u ∧ a.x=a.q ∧ a.t=a.b ∧ u*a.q=d.K+R d a.b ∧
    surv d a.q*m d a.b=u*surv d a.b ∧ v*m d a.b≥u) ∨
   (d.K ≤ H d u v ∧ v*m d a.b=u ∧ u*a.x=d.K+R d a.b ∧ v*surv d a.t=surv d a.q ∧
    a.b=b₀ d u v ∧ 0<m d a.b ∧ a.t+C d a.b=v*a.q ∧
    (a.t+C d a.b)*surv d a.t=a.q*surv d a.q)) ∧
  (d.K=N d u → a.b=0 ∧ a.y=0) ∧ (d.K=H d u v → a.y=0 ∧ a.b=b₀ d u v)
def leader (d : Terms) (u : ℝ) (a : Order) :=
  u*a.x-d.c*a.q+(1-d.tr)*(a.t-a.b)^2/(2*d.U)+(a.t-a.b)*(1-a.t/d.U)
def response (d : Terms) (u v : ℝ) (a : Order) :=
  contract d u v ∧ best d u v a ∧ labels d u v a ∧
  (u=1 → v=1 ∧ a.q=0 ∧ a.x=0 ∧ a.y=0 ∧ a.b=0 ∧ a.t=0 ∧ leader d u a=0 ∧ ret d u a=0)
-- Two continuous laws on [0,1], densities 1 and 2x. The following is the
-- cross-multiplied increasing failure rate comparison for the latter.
theorem ifr (x y : ℝ) (hx : 0 ≤ x) (hy : x < y) (hu : y < 1) :
    0 < 1-y^2 ∧ 0 < 1-x^2 ∧ 2*x*(1-y^2) < 2*y*(1-x^2) := by
  have h : 0 ≤ y := by linarith
  have m₁ := mul_pos (sub_pos.mpr hy) (show 0 < 1+x*y by nlinarith [mul_nonneg hx h])
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · linarith
-- K = 2, c = 1/4. Every offer is in the unfinanced regime. Compare all
-- orders including overstock and the upper envelope of all financed orders.
def mean (tri : Bool) (x : ℝ) := if tri then min x 1 - (min x 1)^3/3 else min x 1 - (min x 1)^2/2
def free (tri : Bool) (u v q : ℝ) :=
  1/4 ≤ u ∧ u ≤ v ∧ v ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ u = 1 - (if tri then q^2 else q)
theorem retail (tri : Bool) (u v q : ℝ) (h : free tri u v q) (x : ℝ) (hx : 0 ≤ x) :
    u*q < 2 ∧ mean tri x-u*x ≤ mean tri q-u*q ∧ mean tri x-2 ≤ mean tri q-u*q := by
  obtain ⟨hu, huv, hv, hq, h1, eq⟩ := h
  have hz : 0 ≤ min x 1 := le_min hx (by norm_num)
  have hz1 := min_le_right x (1:ℝ)
  have hzu := mul_nonneg (show 0 ≤ u by linarith) (sub_nonneg.mpr (min_le_left x (1:ℝ)))
  have hp := mul_nonneg (sq_nonneg (min x 1-q)) (show 0 ≤ min x 1+2*q by linarith)
  have hq3 := mul_nonneg (sq_nonneg q) hq
  have hx3 := mul_nonneg (sq_nonneg (min x 1)) hz
  refine ⟨by nlinarith,?_,?_⟩
  · cases tri <;> simp only [mean,min_eq_left h1,Bool.false_eq_true,if_false,if_true] at eq ⊢ <;>
      rw [eq] at hzu ⊢ <;> nlinarith [sq_nonneg (min x 1-q)]
  · cases tri <;> simp only [mean,min_eq_left h1,Bool.false_eq_true,if_false,if_true] at eq ⊢ <;>
      rw [eq] at hzu ⊢ <;> nlinarith [sq_nonneg (min x 1), sq_nonneg q]
def peak (tri : Bool) (z : ℝ) :=
  (∃ u v q, free tri u v q ∧ (u-1/4)*q=z) ∧
  (∀ u v q, free tri u v q → (u-1/4)*q ≤ z)
theorem profitSeparation : peak true (1/4) ∧ peak false (9/64) ∧ (9/64 : ℝ) < 1/4 := by
  refine ⟨⟨⟨3/4,1,1/2,by norm_num [free]⟩,?_⟩,⟨⟨5/8,1,3/8,by norm_num [free]⟩,?_⟩,by norm_num⟩
  · rintro u v q ⟨_,_,_,hq,_,he⟩
    rw [he]
    simp only [if_true]
    nlinarith [mul_nonneg (sq_nonneg (q-1/2)) (show 0 ≤ q+1 by linarith)]
  · rintro u v q ⟨_,_,_,_,_,he⟩
    rw [he]
    simp only [Bool.false_eq_true, if_false]
    nlinarith [sq_nonneg (q-3/8)]
#print axioms ifr
#print axioms retail
#print axioms profitSeparation

-- Keep K,c and both recovery losses fixed, allow ANY positive uniform width.
def recode (w : ℝ) : Terms := ⟨2,w,1/4,0,0⟩
def cash (q : ℝ) : Order := ⟨q,q,0,0,0⟩
theorem forcedWidth (w u v : ℝ) (a : Order) (hw : 0<w)
    (h : response (recode w) u v a) (hq : a.q=1/2) (hp : leader (recode w) u a=1/4) :
    u=3/4 ∧ w=2 := by
  have hu := h.1.1
  have hv := h.1.2.1.trans h.1.2.2
  obtain ⟨_,hx,hxq,hy,_,ht,branch⟩ := h.2.1.1
  have small : u*a.x < (recode w).K := by
    change u*a.x < 2
    nlinarith
  have noDebt : a.y=0 ∧ a.b=0 :=
    (branch.resolve_right (fun c => (not_le.mpr small) c.1)).2
  have ex : a.x=1/2 := by linarith [noDebt.1]
  have et : a.t=0 := by rw [ht,noDebt.1,noDebt.2];ring
  have eu : u=3/4 := by
    norm_num [leader,recode,hq,ex,noDebt.2,et] at hp
    linarith
  have er : R (recode w) a.b=0 := by
    simp [R,noDebt.2,recode,min_eq_left hw.le]
  refine ⟨eu,?_⟩
  have hl := h.2.2.1.2.2.2.2.2.1
  rcases hl with f|b|t
  · have e := f.2.1
    norm_num [recode,hq,eu] at e
    linarith
  · have e := b.2.2.2.2.1
    rw [er] at e
    norm_num [recode,hq,eu] at e
  · have e := t.2.2.1
    rw [er] at e
    exact False.elim ((not_le.mpr small) (by linarith))
theorem competitor :
    response (recode 2) (5/8) (5/8) (cash (3/4)) ∧
    1/4 < leader (recode 2) (5/8) (cash (3/4)) := by
  refine ⟨⟨by norm_num [contract,recode],⟨by norm_num [alternative,cash,recode],?_⟩,?_,?_⟩,?_⟩
  · intro z h
    obtain ⟨hq,_,hx,hy,hb,ht,_⟩ := h
    have ht0 : 0 ≤ z.t := by linarith
    have ht1 : 0 ≤ min z.t 2 := le_min ht0 (by norm_num)
    have ht2 := min_le_right z.t (2:ℝ)
    have hq2 := min_le_right z.q (2:ℝ)
    have hq1 := min_le_left z.q (2:ℝ)
    norm_num [ret,recode,primitive,cash]
    split
    · nlinarith [sq_nonneg (min z.q 2-3/4)]
    · nlinarith [sq_nonneg (min z.q 2),mul_nonneg ht1 (sub_nonneg.mpr ht2)]
  · norm_num [labels,recode,cash,H,N,b₀,R]
  · norm_num
  · norm_num [leader,recode,cash]
def optimum (w u v : ℝ) (a : Order) :=
  response (recode w) u v a ∧
  ∀ u' v' z, response (recode w) u' v' z → leader (recode w) u' z ≤ leader (recode w) u a
theorem noUniformEncoding :
    (free true (3/4) 1 (1/2) ∧ ((3/4:ℝ)-1/4)*(1/2)=1/4 ∧ peak true (1/4)) ∧
    ¬ ∃ w u v a, 0 < w ∧ optimum w u v a ∧ a.q=1/2 ∧ leader (recode w) u a=1/4 := by
  refine ⟨⟨by norm_num [free], by norm_num,profitSeparation.1⟩,?_⟩
  rintro ⟨w,u,v,a,hw,h,hq,hp⟩
  have e := (forcedWidth w u v a hw h.1 hq hp).2
  subst w
  exact (not_le.mpr competitor.2) ((h.2 _ _ _ competitor.1).trans_eq hp)
#print axioms noUniformEncoding
open MeasureTheory intervalIntegral
open scoped Interval
theorem survival (x : ℝ) (hx : 0 ≤ x) (upper : x ≤ 1) :
    (∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ 2*z) ∧
    (∫ z in (0:ℝ)..1, 2*z) = 1 ∧
    (∫ z in x..(1:ℝ), 2*z) = 1-x^2 := by
  refine ⟨fun z hz => mul_nonneg (by norm_num) hz.1,?_,?_⟩
  · rw [intervalIntegral.integral_const_mul,integral_id]; norm_num
  · rw [intervalIntegral.integral_const_mul,integral_id]; ring
theorem sales (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..(min x 1), (1-t^2)) = mean true x ∧
    (∫ t in (0:ℝ)..(min x 1), (1-t)) = mean false x := by
  constructor
  · rw [intervalIntegral.integral_sub ((show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const).intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ => x^2) from continuous_id.pow 2).intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_pow]
    simp [mean, smul_eq_mul]
    <;> ring
  · rw [intervalIntegral.integral_sub ((show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const).intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
    simp [mean,smul_eq_mul]
    <;> ring
#print axioms survival
#print axioms sales
end Trade
end