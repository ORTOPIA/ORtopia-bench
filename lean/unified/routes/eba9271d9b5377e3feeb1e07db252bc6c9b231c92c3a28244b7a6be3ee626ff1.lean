import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
open WholeReference
open private WholeReference.line WholeReference.mag WholeReference.between WholeReference.cc WholeReference.bit WholeReference.trigEnvelopes WholeReference.trigBound WholeReference.corners WholeReference.voltageCuts from WholeReference
open scoped BigOperators
variable {p : GParam}
set_option maxHeartbeats 12000000
theorem bb (z : Bool) : (if z then (1:ℝ) else 0) = WholeReference.bit z := rfl
theorem nn (z : Bool) : 0 ≤ WholeReference.bit z := by cases z <;> norm_num [WholeReference.bit]
theorem cx (a : ℂ) (b c : ℝ) :
    a * Complex.mk (b/c) 0 = a * (b : ℂ) / (c : ℂ) := by
  change a * ((b/c : ℝ) : ℂ) = _
  rw [Complex.ofReal_div, mul_div_assoc]
theorem sinv (a b : ℝ) (k : Bool) :
    Real.sin (if k then b else a) = if k then Real.sin b else Real.sin a := by cases k <;> simp
theorem proj (a c v w i j f g : ℝ) :
    a - c*(w*i*f+v*j*g) = a - w*c*i*f-v*c*j*g := by ring
theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,model,submitted]
  apply Finset.sum_congr rfl
  intro g _
  cases h : d.leafLine (d.generatorBus g) <;> simp only [sq] <;> rfl

theorem same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (submitted p).feasible d x ↔ (gold p).feasible d x := by
  dsimp only [gold,model,submitted,WholeReference.line,WholeReference.trigEnvelopes,
    WholeReference.trigBound,WholeReference.mag,WholeReference.corners,WholeReference.voltageCuts,
    WholeReference.between]
  simp only [bb,sq,cx, neg_mul, neg_add_eq_sub,
    mul_div_assoc (Real.cos _),sinv, Real.tan_eq_sin_div_cos,
    mul_comm _ (x.weight _ _ _ _ _),mul_comm _ (x.weight _ _ _ _ _ - x.weight _ _ _ _ _),
    Finset.sum_mul, mul_assoc (x.weight _ _ _ _ _),mul_assoc (d.voltage _ _),
    mul_comm (x.product _).re, mul_comm (x.product _).im,
    add_comm (d.angle _ true) (d.angle _ false)]
  constructor
  · rintro ⟨gen,bal,rate,refang,diff,vol,sqv,fw,bw,box,lin,quad,tu,tl,su,sl,wt,prod,cv,lk,wd,cut,bd,cur⟩
    refine ⟨?_,gen,fun i => ⟨refang i,(vol i).2.2.1,(vol i).2.2.2,bal i⟩⟩
    intro e
    refine ⟨(diff e).1,(diff e).2,?_,fw e,bw e,
      ⟨lin e,quad e,tu e,tl e,su e,sl e,box e⟩,
      ⟨fun s => ⟨(wt e s).1,(wt e s).2.1,prod e s,(wt e s).2.2,cv e s⟩,lk e⟩,
      ⟨wd e,?_⟩,(bd e).2,cur e,(bd e).1⟩
    · intro side
      cases side
      · exact ⟨(rate e).1,(sqv e).1.2⟩
      · exact ⟨(rate e).2,(sqv e).2.2⟩
    · intro h
      have a := cut e h
      linarith only [a]
  · rintro ⟨ln,gen,node⟩
    have side e := (ln e).2.2.1
    have trig e := (ln e).2.2.2.2.2.1
    have corner e := (ln e).2.2.2.2.2.2.1
    have pair e := (ln e).2.2.2.2.2.2.2.1
    have current e := (ln e).2.2.2.2.2.2.2.2
    refine ⟨gen,fun i => (node i).2.2.2,fun e => ⟨(side e false).1,(side e true).1⟩,
      fun i => (node i).1,fun e => ⟨(ln e).1,(ln e).2.1⟩,?_,?_,
      fun e => (ln e).2.2.2.1,fun e => (ln e).2.2.2.2.1,
      fun e => (trig e).2.2.2.2.2.2,fun e => (trig e).1,fun e => (trig e).2.1,
      fun e => (trig e).2.2.1,fun e => (trig e).2.2.2.1,fun e => (trig e).2.2.2.2.1,
      fun e => (trig e).2.2.2.2.2.1,fun e s => ⟨((corner e).1 s).1,((corner e).1 s).2.1,
        ((corner e).1 s).2.2.2.1⟩,fun e s => ((corner e).1 s).2.2.1,
      fun e s => ((corner e).1 s).2.2.2.2,fun e => (corner e).2,fun e => (pair e).1,?_,
      fun e => ⟨(current e).2.2,(current e).1⟩,fun e => (current e).2.1⟩
    · intro i
      exact ⟨lt_of_lt_of_le (hd.2.1 i).1 (node i).2.1.1,
        (mul_self_nonneg (x.voltage i)).trans (node i).2.2.1.1,(node i).2.1,(node i).2.2.1⟩
    · intro e
      have pos (s : Bool) := (mul_nonneg (mul_self_nonneg _) (nn (x.useLine e))).trans
        (by simpa only [← mul_assoc] using (side e s).2.2.1)
      exact ⟨⟨pos false,(side e false).2⟩,⟨pos true,(side e true).2⟩⟩
    · intro e h
      have a := (pair e).2 h
      linarith only [a]
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨x,(same d hd x).mpr h,rfl,(cost d x).symm⟩
  · intro d hd x h
    exact ⟨x,(same d hd x).mp h,rfl,cost d x⟩
end
#print axioms cx
#print axioms cost
#print axioms same
#print axioms fullClaim

#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check cx
#check cost
#check same
#check fullClaim
