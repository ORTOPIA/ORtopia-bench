import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Bands
noncomputable section
def levels (M u d q Q S : ℝ) := 0 < q ∧ q ≤ Q ∧ Q < S ∧ S ≤ M ∧ q ≤ u ∧ S-Q ≤ d
def charge (h K k L l q s Z d0 dS : ℝ) := h*Z + (K+k*q)*d0 + (L+l*s)*dS
def vN (S Q q C D s mu v h K k L l : ℝ) :=
 h*((S^2-Q^2)*C/(2*(s*C-q*D)) - q^2*D/(2*(s*C-q*D))-v/(2*mu))
 + ((L+l*s)*C+(K+k*q)*D)*mu/(s*C-q*D)
def vZ (S s q v h K k L l : ℝ) :=
 h*((3*S^2-3*S*s+s^2-q^2)/(3*(2*S-s-q))) +
 ((K/q)+k)*v/(2*S-s-q) + ((L/s)+l)*v/(2*S-s-q)

theorem expCross (b q Q S : ℝ) (hb : b ≠ 0)
    (hq : 0 < q) (hQ : q ≤ Q) (hS : Q < S) :
    (S-Q)*(Real.exp (b*q)-1)-q*(Real.exp (b*S)-Real.exp (b*Q)) < 0 := by
  let f := fun t : ℝ => Real.exp (b*t)
  have hf : StrictConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ hxy a c ha hc hsum
    have H := strictConvexOn_exp.2 (Set.mem_univ (b*x)) (Set.mem_univ (b*y))
      (fun he => hxy (mul_left_cancel₀ hb he)) ha hc hsum
    dsimp [f]
    change Real.exp (b*(a*x+c*y)) < a*Real.exp (b*x)+c*Real.exp (b*y)
    convert H using 2 <;> simp only [smul_eq_mul] <;> ring
  have ord : (f q-f 0)/(q-0) < (f S-f Q)/(S-Q) := by
    rcases lt_or_eq_of_le hQ with hp|hp
    · exact (hf.slope_strict_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) hq hp).trans
        (hf.slope_strict_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) hp hS)
    · subst Q
      exact hf.slope_strict_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) hq hS
  dsimp [f] at ord
  simp only [mul_zero, Real.exp_zero, sub_zero] at ord
  have h := (div_lt_div_iff hq (sub_pos.mpr hS)).mp ord
  nlinarith

theorem nonzeroCost (S Q q C D s mu v h K k L l : ℝ) :
    charge h K k L l q s (((S^2-Q^2)*C-q^2*D)/(2*(s*C-q*D))-v/(2*mu))
      (mu*D/(s*C-q*D)) (mu*C/(s*C-q*D)) = vN S Q q C D s mu v h K k L l := by
  unfold charge vN
  simp only [div_eq_mul_inv]
  ring

theorem zeroCost (S Q q s v h K k L l : ℝ) (h1 : 0<q) (h2 : 0<s)
    (hs : s=S-Q) (hQ : q ≤ Q) :
    charge h K k L l q s ((3*S^2-3*S*s+s^2-q^2)/(3*(2*S-s-q)))
      (v/(q*(2*S-s-q))) (v/(s*(2*S-s-q))) = vZ S s q v h K k L l := by
  have hr : 0<2*S-s-q := by linarith
  unfold charge vZ
  field_simp
  <;> ring
#print axioms expCross
#print axioms nonzeroCost
#print axioms zeroCost
def explicit (S Q q s mu v h K k L l C D : ℝ) : ℝ :=
  if mu=0 then vZ S s q v h K k L l else vN S Q q C D s mu v h K k L l
def occupation (S Q q s mu v h K k L l C D : ℝ) : ℝ :=
  if mu=0 then charge h K k L l q s ((3*S^2-3*S*s+s^2-q^2)/(3*(2*S-s-q)))
     (v/(q*(2*S-s-q))) (v/(s*(2*S-s-q)))
  else charge h K k L l q s (((S^2-Q^2)*C-q^2*D)/(2*(s*C-q*D))-v/(2*mu))
     (mu*D/(s*C-q*D)) (mu*C/(s*C-q*D))
theorem whole (M u d q Q S mu v h K k L l C D z : ℝ) :
  (levels M u d q Q S ∧ z=explicit S Q q (S-Q) mu v h K k L l C D) ↔
   ∃ s, s=S-Q ∧ levels M u d q Q S ∧ z=occupation S Q q s mu v h K k L l C D := by
  have e (feas : levels M u d q Q S) :
     occupation S Q q (S-Q) mu v h K k L l C D = explicit S Q q (S-Q) mu v h K k L l C D := by
    by_cases hm : mu=0
    · simp only [explicit,occupation,if_pos hm]
      exact zeroCost S Q q (S-Q) v h K k L l feas.1 (sub_pos.mpr feas.2.2.1) rfl feas.2.1
    · simp only [explicit,occupation,if_neg hm]
      exact nonzeroCost _ _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · rintro ⟨f,hz⟩
    exact ⟨_,rfl,f,hz.trans (e f).symm⟩
  · rintro ⟨_,rfl,f,hz⟩
    exact ⟨f,hz.trans (e f)⟩
#print axioms whole
theorem balancesN (S Q q s mu v C D Z a b : ℝ)
    (hm : mu ≠ 0) (hd : s*C-q*D ≠ 0)
    (h1 : mu+q*a-s*b=0) (h2 : v+2*mu*Z+q^2*a+(Q^2-S^2)*b=0)
    (h3 : C*a-D*b=0) :
    a=mu*D/(s*C-q*D) ∧ b=mu*C/(s*C-q*D) ∧
    Z=((S^2-Q^2)*C-q^2*D)/(2*(s*C-q*D))-v/(2*mu) := by
  have ha : a=mu*D/(s*C-q*D) := by
    apply (eq_div_iff hd).mpr; linear_combination s*h3-D*h1
  have hb : b=mu*C/(s*C-q*D) := by
    apply (eq_div_iff hd).mpr; linear_combination q*h3-C*h1
  refine ⟨ha,hb,?_⟩
  rw [ha,hb] at h2
  field_simp [hd,hm] at h2 ⊢
  nlinarith only [h2]

theorem balancesZ (S Q q s v Z a b : ℝ) (hv : 0<v) (hq : 0<q)
    (hQ : q ≤ Q) (hs : 0<s) (hS : S=Q+s)
    (h1 : q*a-s*b=0) (h2 : v+q^2*a+(Q^2-S^2)*b=0)
    (h3 : 3*v*Z+q^3*a+(Q^3-S^3)*b=0) :
    a=v/(q*(2*S-s-q)) ∧ b=v/(s*(2*S-s-q)) ∧
    Z=(3*S^2-3*S*s+s^2-q^2)/(3*(2*S-s-q)) := by
  subst S
  have hr : 0<2*(Q+s)-s-q := by linarith
  have ha : a=v/(q*(2*(Q+s)-s-q)) := by
    apply (eq_div_iff (ne_of_gt (mul_pos hq hr))).mpr
    linear_combination (2*Q+s)*h1 - h2
  have hb : b=v/(s*(2*(Q+s)-s-q)) := by
    apply (eq_div_iff (ne_of_gt (mul_pos hs hr))).mpr
    linear_combination q*h1 - h2
  refine ⟨ha,hb,?_⟩
  rw [ha,hb] at h3
  field_simp [ne_of_gt hq,ne_of_gt hr,ne_of_gt hs] at h3
  apply (eq_div_iff (by positivity)).mpr
  apply mul_left_cancel₀ (ne_of_gt (mul_pos hr (mul_pos hv (mul_pos hq hs))))
  nlinarith only [h3]
#print axioms balancesN
#print axioms balancesZ
theorem extendN (S Q q s mu v C D : ℝ) (hm : mu ≠ 0) (hd : s*C-q*D ≠ 0) :
    let a := mu*D/(s*C-q*D)
    let b := mu*C/(s*C-q*D)
    let Z := ((S^2-Q^2)*C-q^2*D)/(2*(s*C-q*D))-v/(2*mu)
    (mu+q*a-s*b=0) ∧ (v+2*mu*Z+q^2*a+(Q^2-S^2)*b=0) ∧ (C*a-D*b=0) := by
  dsimp only
  constructor
  · field_simp [hm,hd]; ring
  constructor <;> field_simp [hm,hd] <;> ring
theorem extendZ (Q q s v : ℝ) (hq : 0<q) (hQ : q ≤ Q) (hs : 0<s) :
    let S := Q+s
    let a := v/(q*(2*S-s-q))
    let b := v/(s*(2*S-s-q))
    let Z := (3*S^2-3*S*s+s^2-q^2)/(3*(2*S-s-q))
    (q*a-s*b=0) ∧ (v+q^2*a+(Q^2-S^2)*b=0) ∧ (3*v*Z+q^3*a+(Q^3-S^3)*b=0) := by
  dsimp only
  have hr : 0<2*(Q+s)-s-q := by linarith
  constructor
  · field_simp [ne_of_gt hr, ne_of_gt hq, ne_of_gt hs]
    <;> ring
  constructor <;> field_simp [ne_of_gt hr, ne_of_gt hq, ne_of_gt hs] <;> ring
#print axioms extendN
#print axioms extendZ
end
end Bands

namespace DeepSeek
noncomputable section
open Bands
def submitted (M u d q Q S mu v h K k L l : ℝ) : ℝ :=
  let s:=S-Q
  let b:=2*mu/v
  let C:=Real.exp (-b*q)-1
  let D:=Real.exp (-b*S)-Real.exp (-b*Q)
  let den:=s*C-q*D
  if mu≠0 then
    let delta0:=mu*D/den
    let deltaS:=mu*C/den
    let mean:=((S^2-Q^2)*C-q^2*D)/(2*den)-v/(2*mu)
    h*mean+(K+k*q)*delta0+(L+l*s)*deltaS
  else
    let a:=v/(2*S-s-q)
    let mean:=(3*S^2-3*S*s+s^2-q^2)/(3*(2*S-s-q))
    h*mean+(K/q+k)*a+(L/s+l)*a
def reference (q Q S mu v h K k L l : ℝ) : ℝ :=
  let b:=2*mu/v
  explicit S Q q (S-Q) mu v h K k L l (Real.exp (-b*q)-1) (Real.exp (-b*S)-Real.exp (-b*Q))
theorem costEq (M u d q Q S mu v h K k L l : ℝ) :
    submitted M u d q Q S mu v h K k L l = reference q Q S mu v h K k L l := by
  by_cases hm : mu=0
  · simp only [submitted,reference,explicit,hm,ne_eq,not_true_eq_false,if_false,if_true,vZ]
    ring
  · simp only [submitted,reference,explicit,if_pos hm,if_neg hm]
    exact nonzeroCost _ _ _ _ _ _ _ _ _ _ _ _ _
def band (G : Set ℝ) (M u d : ℝ) (t : ℝ×ℝ×ℝ) := levels M u d t.1 t.2.1 t.2.2 ∧
  t.1∈G ∧ t.2.1∈G ∧ t.2.2∈G
theorem projectedGraph (G : Set ℝ) (M u d mu v h K k L l : ℝ) :
    {b : (ℝ×ℝ×ℝ)×ℝ | band G M u d b.1 ∧ b.2 =
       submitted M u d b.1.1 b.1.2.1 b.1.2.2 mu v h K k L l} =
    {b : (ℝ×ℝ×ℝ)×ℝ | band G M u d b.1 ∧ b.2 =
       reference b.1.1 b.1.2.1 b.1.2.2 mu v h K k L l} := by
  ext b; simp only [Set.mem_setOf_eq,costEq]
theorem optima (G : Set ℝ) (M u d mu v h K k L l : ℝ) :
    {b | band G M u d b ∧ ∀ y, band G M u d y →
      submitted M u d b.1 b.2.1 b.2.2 mu v h K k L l ≤ submitted M u d y.1 y.2.1 y.2.2 mu v h K k L l} =
    {b | band G M u d b ∧ ∀ y, band G M u d y →
      reference b.1 b.2.1 b.2.2 mu v h K k L l ≤ reference y.1 y.2.1 y.2.2 mu v h K k L l} := by
  ext b; simp only [Set.mem_setOf_eq,costEq]
#print axioms projectedGraph
#print axioms optima
end
end DeepSeek
