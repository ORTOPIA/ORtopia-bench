import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Tactic.FieldSimp
namespace Charge
open ChargerRing
open scoped BigOperators
variable {p : GParam} {d : GInput p} {x : GPlan p}
theorem distinct (d : GInput p) (i : Site p) : d.next i ≠ i := by
  intro h
  have e := d.next_eq i
  rw [h] at e
  have a := p.ringSize
  have b := i.isLt
  by_cases m : i.val + 1 < p.n
  · rw [Nat.mod_eq_of_lt m] at e; omega
  · rw [show i.val + 1 = p.n from by omega,Nat.mod_self] at e
    omega

def entering (d : GInput p) (x : GPlan p) (i : Site p) :=
  ∑ j, if d.next j = i then x.evFlow j else 0
def road (d : GInput p) (f : Site p → ℝ) (i : Site p) :=
  ∑ j, if j=i ∨ d.next j=i then f j else 0
theorem direct (d : GInput p) (f : Site p → ℝ) (i : Site p) :
    (∑ j, if d.next j = i then f j else 0) = f (d.next.symm i) := by
  simp only [d.next.apply_eq_iff_eq_symm_apply]
  simp
theorem incoming (d : GInput p) (x : GPlan p) (i : Site p) :
    entering d x i = arrival d x i := direct d x.evFlow i
theorem segment (d : GInput p) (f : Site p → ℝ) (i : Site p) :
    road d f i = f i + f (d.next.symm i) := by
  have split : ∀ j, (if j=i ∨ d.next j=i then f j else 0) =
      (if j=i then f j else 0) + (if d.next j=i then f j else 0) := by
    intro j
    by_cases h : j=i
    · subst j; simp [distinct d i]
    · simp [h]
  simp only [road,split,Finset.sum_add_distrib,direct]
  simp
theorem stable (hx : feasible d x) (i : Site p) :
    0 < arrival d x i ∧ arrival d x i < d.mu i ∧
    (x.chargers i = 1 ∨ x.chargers i = 2) := by
  have positive := (hx i).2.2.1.mp (every_station_opens d x hx i)
  have cap := (hx i).2.2.2.1
  have q := d.demand (d.next.symm i)
  rw [Equiv.apply_symm_apply] at q
  rw [arrival,(hx _).1]
  exact ⟨q.1,q.2.2.2.2,by omega⟩
theorem legal (d : GInput p) (x : GPlan p) : (submitted p).feasible d x ↔ feasible d x := by
  constructor
  · intro h i
    have openAll : ∀ k, x.built k = true ∧ x.chargers k > 0 := by
      intro k
      have flowPos : x.evFlow (d.next.symm k) > 0 := (h.2.1 _).1.symm ▸ (d.demand _).1
      have state := (h.2.2.1 _ flowPos).1
      rwa [Equiv.apply_symm_apply] at state
    have cap := (h.1 i).1
    rw [if_pos (openAll i).1,mul_one] at cap
    refine ⟨(h.2.1 i).1,(h.2.1 i).2.1,iff_of_true (openAll i).1 (openAll i).2,?_,?_⟩
    · exact_mod_cast cap
    · simp only [depletion,if_pos (openAll _).1]
      exact (d.riskGap i).1.le
  · intro h
    have built := every_station_opens d x h
    have pos : ∀ i, 0 < x.chargers i := fun i => (h i).2.2.1.mp (built i)
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      simp only [built,if_true,mul_one,true_and,pos]
      exact ⟨by exact_mod_cast (h i).2.2.2.1,(d.riskGap i).1.le⟩
    · intro i
      have e := d.demand i
      rw [(h i).1,(h i).2.1]
      exact ⟨rfl,rfl,⟨e.1.le,e.2.1⟩,e.2.2.1.le,e.2.2.2.1⟩
    · intro i _
      have b := (d.riskGap i).1
      have small : ∀ z, z ≤ max (d.length i) (d.length (d.next i)) →
          min 1 (z/d.rangeUpper) < d.alpha := fun z h =>
        lt_of_le_of_lt (min_le_min_left _ (div_le_div_of_nonneg_right h d.positive.1.le)) b
      exact ⟨⟨built _,pos _⟩,small _ (le_max_left _ _),small _ (le_max_right _ _),(d.riskGap _).2⟩
    · intro i
      obtain ⟨a,b,c⟩ := stable h i
      have e := incoming d x i
      unfold entering at e
      rw [e]
      refine Or.inr ⟨a,pos i,?_⟩
      rcases c with c|c <;> rw [c] <;> norm_num <;> linarith

def rawWait (rate μ : ℝ) (n : Nat) :=
  let s := (n:ℝ)*μ-rate
  1/μ + rate / ((s*s) * ((if n=1 then 1 else 1+μ/rate) + rate/s))
theorem one (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    rawWait a b 1 = 1/(b-a) := by
  have B := ha.trans hb
  have h : 0 < b-a := sub_pos.mpr hb
  have s : 0 < 1+a/(b-a) := by positivity
  norm_num [rawWait]
  field_simp
  ring
theorem two (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    rawWait a b 2 = 4*b/(4*b^2-a^2) := by
  have B := ha.trans hb
  have h : 0 < 2*b-a := by linarith
  have q : 0 < 4*b^2-a^2 := by nlinarith [mul_pos h (show 0 < 2*b+a by positivity)]
  have s : 0 < 1+b/a+a/(2*b-a) := by positivity
  norm_num [rawWait]
  field_simp
  ring

def actual (d : GInput p) (x : GPlan p) (i : Site p) :=
  let q := road d (fun j => x.evFlow j + x.gasFlow j) i
  d.free i + (15/100*d.free i/(d.roadCapacity i)^4)*(q^4 + 6*(d.center i*d.center i)*q)
theorem exactTime (d : GInput p) (x : GPlan p) (i : Site p) : actual d x i = time d x i := by
  simp only [actual,segment,time,flow,arrival,gasoline]
  ring
def site (d : GInput p) (x : GPlan p) (i : Site p) :=
  let f := actual d x i
  let a := entering d x i
  let n := x.chargers i
  let w := if a>0 then a * rawWait a (d.mu i) n else 0
  (d.siteCost i * (if x.built i then 1 else 0) + d.chargerCost i*(n:ℝ)) +
    d.valueTime*((f+actual d x (d.next i))*(x.evFlow i+x.gasFlow i)+w) +
    (d.coCost*road d x.gasFlow i)*((11063927/1000000)*f*Real.exp ((8493/1000000)*d.length i/f))
def shifted (d : GInput p) (x : GPlan p) (i : Site p) :=
  d.valueTime*time d x i*(x.evFlow (d.next.symm i)+x.gasFlow (d.next.symm i))
theorem regroup (hx : feasible d x) (i : Site p) :
    site d x i = siteTotal d x i + shifted d x (d.next i) - shifted d x i := by
  obtain ⟨a,b,c⟩ := stable hx i
  have wait : rawWait (arrival d x i) (d.mu i) (x.chargers i) = waitTime d x i := by
    rcases c with c|c
    · simp [waitTime,c,one _ _ a b]
    · simp [waitTime,c,two _ _ a b]
  simp only [site,siteTotal,exactTime,incoming,if_pos (show arrival d x i > 0 from a),wait,segment,shifted,Equiv.symm_apply_apply,
    every_station_opens d x hx,if_true,flow,gasoline]
  simp only [arrival]
  ring
theorem payout (hx : feasible d x) : (submitted p).value d x = (gold p).value d x := by
  change (∑ i,site d x i) = ∑ i,siteTotal d x i
  simp only [regroup hx,Finset.sum_sub_distrib,Finset.sum_add_distrib,d.next.sum_comp]
  ring
end Charge
open Charge ChargerRing
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨x,(legal d x).mpr h,rfl,payout h⟩
  · exact fun d _ x h => ⟨x,(legal d x).mp h,rfl,(payout ((legal d x).mp h)).symm⟩
end
#print axioms Charge.incoming
#print axioms Charge.segment
#print axioms Charge.stable
#print axioms Charge.legal
#print axioms Charge.one
#print axioms Charge.two
#print axioms Charge.exactTime
#print axioms Charge.regroup
#print axioms Charge.payout
#print axioms effective

#check Charge.incoming
#check Charge.segment
#check Charge.stable
#check Charge.legal
#check Charge.one
#check Charge.two
#check Charge.exactTime
#check Charge.regroup
#check Charge.payout
#check effective
