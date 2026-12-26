import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral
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
-- import Mathlib.MeasureTheory.Integral.IntervalIntegral
namespace Retail
open UniformStock MeasureTheory
def data : Input := ⟨.repeating,100,1,2,1,1,1,1,0,0⟩
def c : Cycle := ⟨1,1,fun x => if x<1 then 0 else 1⟩
def s := stationary c
theorem low (h : List Record) {x : ℝ} (hx : x < 1) : s h x = ⟨1,0⟩ := by
  simp [s,stationary,c,hx]
theorem lowPath (n : Nat) :
    ∃ a b : ℝ, ∀ (h : List Record) (x : ℝ), x<1 →
      implementable data s n h x ∧ expected data s n h x = a*x+b := by
  induction n with
  | zero => exact ⟨0,0, fun h x _ => by simp [implementable,expected]⟩
  | succ n ih =>
    obtain ⟨a,b,ih⟩ := ih
    let f := fun e : ℝ => -2+(a*(1-(3+e))+b)
    let B := Set.Icc (-(1:ℝ)) 1
    have H : IntegrableOn f B := by
      have cont : Continuous f := by dsimp only [f]; fun_prop
      exact cont.continuousOn.integrableOn_Icc
    refine ⟨1,(∫ e in B,f e)/2,?_⟩
    intro h x hx
    let g := fun e : ℝ => profit data x ⟨1,0⟩ (3+e) +
      expected data s n (h++[⟨⟨1,0⟩,3+e⟩]) (1-(3+e))
    have z : Set.EqOn g (fun e => x+f e) B := by
      intro e he
      have ne : 1-(3+e)<1 := by linarith [he.1]
      dsimp only [g]
      rw [(ih _ _ ne).2]
      simp [profit,realCost,data,hx,f]; ring
    have calcMean : mean data 0 = 3 := by norm_num [mean,data]
    have k : IntegrableOn (fun _ => x) B := continuous_const.continuousOn.integrableOn_Icc
    constructor
    · rw [implementable,low h hx]
      dsimp only
      rw [calcMean]
      refine ⟨hx.le,le_rfl,zero_le_one,?_,?_⟩
      · exact IntegrableOn.congr_fun (k.add H) z.symm measurableSet_Icc
      · intro e he
        have hu : -1 ≤ e := he.1
        exact (ih _ _ (by linarith)).1
    · rw [expected,low h hx]
      dsimp only
      rw [calcMean]
      change (∫ e in B,g e)/(2*1) = _
      rw [setIntegral_congr measurableSet_Icc z, integral_add k H,
          setIntegral_const]
      simp [B,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 - -1),smul_eq_mul]
      ring
theorem full (n : Nat) : implementable data s (n+1) [] 1 := by
  obtain ⟨a,b,ih⟩ := lowPath n
  rw [implementable,show s [] 1 = ⟨1,1⟩ by simp [s,stationary,c]]
  dsimp only
  rw [show mean data 1 = 2 by norm_num [mean,data]]
  refine ⟨le_rfl,zero_le_one,le_rfl,?_,?_⟩
  · let f := fun e : ℝ => (2+e)+(a*(1-(2+e))+b)
    have H : Continuous f := by dsimp only [f]; fun_prop
    apply H.continuousOn.integrableOn_Icc.congr_fun _ measurableSet_Icc
    intro e he
    have l : -1 ≤ e := he.1
    have ne : 1-(2+e)<1 := by linarith
    dsimp only
    rw [(ih _ _ ne).2]
    simp [f,profit,realCost,data]
  · intro e he
    have hu : -1 ≤ e := he.1
    exact (ih _ _ (by linarith)).1
theorem legal : (gold ()).accepts data ∧ (gold ()).feasible data (.fixedCycle c) := by
  constructor
  · norm_num [gold,WholeReference.model,model,data]
  · refine ⟨le_rfl,?_,?_,full 99⟩
    · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    · intro x
      dsimp [c]; split <;> norm_num
-- Formula f19 sets y=Y(x), p=price(y), independent of all further variables.
def postOrder (u : Cycle) (x : ℝ) : Order :=
  let y := if x<u.threshold then u.level else x
  ⟨y,u.price y⟩
theorem noPostOrder {e : ℝ} (he : e ∈ Set.Icc (-(1:ℝ)) 1) :
    ¬ ∃ u : Cycle, postOrder u 1 = s [] 1 ∧
      postOrder u (1-(2+e)) = s [⟨s [] 1,2+e⟩] (1-(2+e)) := by
  rintro ⟨u,h₁,h₂⟩
  have bound := he.1
  rw [low _ (by linarith)] at h₂
  rw [show s [] 1 = ⟨1,1⟩ by simp [s,stationary,c]] at h₁
  have e₁ := congrArg Order.target h₁
  have e₂ := congrArg Order.target h₂
  have p₁ := congrArg Order.price h₁
  have p₂ := congrArg Order.price h₂
  dsimp only [postOrder] at e₁ e₂ p₁ p₂
  rw [e₁] at p₁
  rw [e₂] at p₂
  exact one_ne_zero (p₁.symm.trans p₂)
end Retail
open Retail
theorem effective : (gold ()).accepts data ∧
    (gold ()).feasible data (UniformStock.Plan.fixedCycle c) ∧
    ∀ e ∈ Set.Icc (-(1:ℝ)) 1, ¬ ∃ u : UniformStock.Cycle,
      postOrder u 1 = s [] 1 ∧ postOrder u (1-(2+e)) = s [⟨s [] 1,2+e⟩] (1-(2+e)) :=
  ⟨legal.1,legal.2,fun _ h => noPostOrder h⟩
end
#print axioms Retail.lowPath
#print axioms Retail.full
#print axioms Retail.legal
#print axioms Retail.noPostOrder
#print axioms effective


-- The witness here is independent of the fixed-cycle observation above.
-- On the finite task the reference outputs two different regrets on one
-- input.  No interpretation of the scalar benchmark can make both zero.
noncomputable section
namespace Regret465
open UniformStock MeasureTheory
def testData : Input := ⟨.finite,1,0,2,1,1,0,1,0,0⟩
def policy (t : ℝ) : Rule := fun _ _ => ⟨t,0⟩
theorem good : (gold ()).accepts testData := by
  norm_num [gold,WholeReference.model,model,testData]
theorem feasible (t : ℝ) (ht : 0 ≤ t) :
    (gold ()).feasible testData (Plan.adaptive (policy t)) := by
  change implementable testData (policy t) 1 [] 0
  rw [implementable]
  refine ⟨ht,le_rfl,zero_le_one,?_,fun _ _ => trivial⟩
  simp [policy,testData,expected,profit,realCost]
theorem totalValue (t : ℝ) : total testData (policy t) = -t := by
  simp [total,testData,policy,expected,avg,profit,realCost,setIntegral_const,
    Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 - -1),smul_eq_mul]
  <;> ring
theorem reported (y : (submitted ()).Raw testData) :
    ((submitted ()).value testData y).2 = 0 := by
  simp [submitted,testData]
end Regret465
open Regret465
theorem checkedDifference : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  have forced (t : ℝ) (ht : 0 ≤ t) : UniformStock.benchmark testData = -t := by
    let a := UniformStock.Plan.adaptive (policy t)
    have h := (he ()).2 testData good ((gold ()).observe testData a) ((gold ()).value testData a)
    obtain ⟨y, _, _, hv⟩ := h.mp ⟨a, feasible t ht, rfl, rfl⟩
    have x := (congrArg Prod.snd hv).symm.trans (reported y)
    change UniformStock.benchmark testData - UniformStock.total testData (policy t) = 0 at x
    exact (sub_eq_zero.mp x).trans (totalValue t)
  have a := forced 0 le_rfl
  have b := forced 1 zero_le_one
  linarith
end
#print axioms checkedDifference
