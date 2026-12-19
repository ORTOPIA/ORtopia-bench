import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open scoped BigOperators
open WholeReference
namespace Supplemental
noncomputable section
-- Reduced one-dimensional law, with the positive third Gaussian half-moment
-- absorbed in the cost scale. The derivation from the fixed menu is in P0472.md.
def penalty (s : ℝ) := (28/25:ℝ)*(1-s)+(2/5:ℝ)*(1-s)^2
def seller (s : ℝ) := (1-s)*((1+s)*Real.sqrt (1-s^2))-penalty s
theorem tied (s : ℝ) (hs : s∈Set.Ioc (0:ℝ) 1) :
    seller s≤0 ∧ (seller s=0 ↔ s=3/5 ∨ s=1) := by
  have ss : 0≤1-s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤1+s by linarith [hs.1])]
  let r := (1+s)*Real.sqrt (1-s^2)
  let v := (28/25:ℝ)+(2/5)*(1-s)
  have r0 : 0≤r:=mul_nonneg (by linarith [hs.1]) (Real.sqrt_nonneg _)
  have vp : 0<v:=by dsimp [v];linarith [hs.2]
  have factor : v^2-r^2=(5*s-3)^2*(25*s^2+80*s+91)/625 := by
    dsimp [v,r];rw [mul_pow,Real.sq_sqrt ss];ring
  have quad : 0<25*s^2+80*s+91 := by nlinarith [sq_nonneg s,hs.1]
  have rv : r≤v := by
    by_contra! h
    have bad:=mul_pos (sub_pos.mpr h) (show 0<r+v by linarith)
    have nonneg : 0≤v^2-r^2 := by rw [factor]; positivity
    nlinarith only [nonneg,bad]
  have eqn : seller s=(1-s)*(r-v) := by dsimp [seller,penalty,r,v];ring
  rw [eqn];constructor
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) (sub_nonpos.mpr rv)
  · constructor
    · intro h;rcases mul_eq_zero.mp h with e|e
      · right;linarith
      · left;have e':r=v:=sub_eq_zero.mp e
        rw [e',sub_self,eq_comm,div_eq_zero_iff] at factor
        rcases factor with f|f
        · rcases mul_eq_zero.mp f with f|f
          · nlinarith
          · linarith
        · norm_num at f
    · rintro (e|e)
      · have zero : 5*s-3=0 := by linarith
        have same : v^2=r^2 := by rw [zero] at factor; norm_num at factor; linarith
        have : r=v := by nlinarith only [same,r0,vp]
        rw [this];ring
      · rw [e];ring
theorem distinctProducerValues (third mismatch : ℝ) (moment : 0≤third) (bound : mismatch≤3/2) :
    (3/2:ℝ)*10*(4/5)^2-(27/4:ℝ)*10^2*(4/5)^4-third*(4/5)^3-mismatch*(3/5)< -mismatch := by linarith
theorem certificate (s : ℝ) (hs : s∈Set.Ioc (0:ℝ) 1) : seller s≤0 ∧ (seller s=0 ↔ s=3/5 ∨ s=1) := tied s hs
def utility (x:ℝ) := 10*(max x 0)^3
def commission (x:ℝ) := 30*(max x 0)^2
def menu : Menu := ⟨commission,fun r=>utility r-r*commission r-(commission r)^2/2⟩
theorem truthful (x r : ℝ) : sellerPay menu x r ≤ sellerPay menu x x := by
  have identity (a b : ℝ) : sellerPay menu a b = utility b+commission b*(a-b) := by
    unfold sellerPay menu;ring
  rw [identity,identity];simp only [sub_self,mul_zero,add_zero]
  unfold utility commission
  by_cases hr:0≤r
  · rw [max_eq_left hr]
    by_cases hx:0≤x
    · rw [max_eq_left hx]
      nlinarith only [mul_nonneg (sq_nonneg (x-r)) (show 0≤x+2*r by linarith)]
    · rw [max_eq_right (le_of_not_ge hx)]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_ge hx),pow_nonneg hr 3]
  · rw [max_eq_right (le_of_not_ge hr)];nlinarith only [pow_nonneg (le_max_right x 0) 3]
open MeasureTheory
theorem originalResponse (d : ContractData) (c : ℝ) (c0 : 0<c)
    (pay : ∀ t∈domain, payoff d menu t=c*seller t)
    (ints : ∀ t∈domain,Integrable (fun a=>sellerPay menu a a) (posterior d t) ∧
      Integrable (fun a=>a+menu.commission a) (posterior d t) ∧
      Integrable (fun a=>(menu.commission a)^2/2) (posterior d t))
    (s : ℝ) (hs : s∈domain) :
    (model ()).feasible d ⟨menu,s⟩ ↔ s=3/5 ∨ s=1 := by
  constructor
  · intro f
    have nn:=f.2.2.2.2.1
    change 0≤payoff d menu s at nn
    rw [pay s hs] at nn
    exact (tied s hs).2.mp (le_antisymm (tied s hs).1 (nonneg_of_mul_nonneg_right nn c0))
  · intro eqn
    have gain : payoff d menu s=0 := by rw [pay s hs,(tied s hs).2.mpr eqn,mul_zero]
    refine ⟨hs,fun a=>?_,truthful,?_,gain.ge,(ints s hs).2⟩
    · exact mul_nonneg (by norm_num) (sq_nonneg _)
    · intro t ht;refine ⟨(ints t ht).1,?_⟩
      rw [gain,pay t ht];exact mul_nonpos_of_nonneg_of_nonpos c0.le (tied t ht).1
theorem fixedSelectorGap (a b selected : ℝ) (lt : a<b) : ¬ (a=selected ∧ b=selected) := by
  rintro ⟨rfl,rfl⟩;exact (lt_irrefl _ lt)
#print axioms truthful
#print axioms originalResponse
#print axioms fixedSelectorGap
#print axioms distinctProducerValues
#print axioms certificate
end
end Supplemental
