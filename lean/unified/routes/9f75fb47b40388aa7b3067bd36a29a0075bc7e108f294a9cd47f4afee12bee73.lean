import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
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
-- import Mathlib.Tactic.FinCases
namespace Braking
open WholeReference
open scoped BigOperators
variable {p : GParam}
def quad {n : Nat} (A : Mat n) (u : Vec n) := ∑ i,∑ j, u i*A i j*u j
theorem quadratic {n : Nat} (A : Mat n) (u : Vec n) : dot u (act A u) = quad A u := by
  simp only [dot,act,quad,Finset.mul_sum,mul_assoc]
theorem cross {n : Nat} (u v : Vec n) : dot u v = ∑ i,v i*u i :=
  Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
def shift (A : Mat 4) := fun i j => A i j - if i=j then 1 else 0
theorem minusId (A : Mat 4) (f : Vec 4) :
    dot f (act (fun i j => A i j - if i=j then 1 else 0) f) = quad A f - ∑ i,f i*f i := by
  rw [quadratic]
  simp [quad,mul_sub,sub_mul,Finset.sum_sub_distrib]
def aux (d : GInput p) (x : Decision p) (t : Stage p) (i : Fin 4) :=
  -x.vector t i - act (x.Q t) (d.mean t) i
def lift (d : GInput p) (x : Decision p) : (submitted p).Raw d :=
  (x.accel,x.state,x.r,x.s,x.vector,aux d x,x.Q,x.P,x.liftedState,x.liftedAction)
def read (d : GInput p) (x : (submitted p).Raw d) : Decision p :=
  ⟨x.1,x.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.1,x.2.2.2.2.1,x.2.2.1,x.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2,x.2.2.2.2.2.2.2.2.1⟩
theorem restore (d : GInput p) (x : (submitted p).Raw d) (h : (submitted p).feasible d x) :
    lift d (read d x) = x := by
  have e : aux d (read d x) = x.2.2.2.2.2.1 := funext fun t => funext fun i =>
    (h.2.2.2.2.2.2.1 t i).symm
  rw [lift,e]
  rfl
def off (d : GInput p) (x : Decision p) (t : Stage p) (i : Fin 4) :=
  let v := x.state t.castSucc
  aux d x t i/2 + if i.val=0 then v 0+d.minGapTime*v 1 else if i.val=2 then v 0 else v 1
def trace (d : GInput p) (x : Decision p) (t : Stage p) :=
  let L := x.liftedState t
  2*L 0 0+d.minGapTime*(L 0 1+L 1 0)+(2+d.minGapTime*d.minGapTime)*L 1 1
def reduced (d : GInput p) (x : Decision p) (t : Stage p) :=
  let b := x.state t.castSucc
  let a := x.accel t
  let n := x.state t.succ
  let step := (d.step:ℝ)+(t.val:ℝ)
  (n 0=b 0+d.dt*b 1+(d.dt*d.dt*a)/2 ∧ n 1=b 1+d.dt*a) ∧
  (d.loAccel ≤ a ∧ a ≤ d.hiAccel) ∧ b 1 ≤ d.limit ∧
  ((step≥d.redStart ∧ step≤d.redEnd) →
    b 0+Real.sqrt (d.gammaOne*d.signalCov t 0 0/(1-d.gammaOne)) ≤ d.precedingMean t 0-d.jamSpacing) ∧
  b 0+d.minGapTime*b 1+Real.sqrt (d.gammaTwo*d.safeCov t 0 0/(1-d.gammaTwo)) ≤ d.precedingMean t 0-d.jamSpacing ∧
  (∀ f z, 0 ≤ quad (x.Q t) f - (∑ i,f i*f i) + 2*z*(∑ i,f i*off d x t i) +
    z*z*(x.r t-trace d x t-x.liftedAction t)) ∧
  (∀ f z, 0 ≤ quad (x.P t) f + 2*z*(∑ i,f i*x.vector t i) + z*z*x.s t) ∧
  (∀ i j,x.Q t i j=x.Q t j i ∧ x.P t i j=x.P t j i) ∧ sym (x.liftedState t) ∧
  (∀ f,0 ≤ quad (x.Q t) f) ∧ 0 ≤ x.r t ∧ (∀ g, 0 ≤ quad (x.liftedState t) g) ∧ 0 ≤ x.liftedAction t
theorem phase (d : GInput p) (x : Decision p) (t : Stage p) : stageOK d x t ↔ reduced d x t := by
  let z := x.state t.castSucc
  let L := x.liftedState t
  let g := d.minGapTime
  have norm : ∀ i : Fin 4, (-x.vector t i - act (x.Q t) (d.mean t) i)/2 +
      (if i=0 then z 0+g*z 1 else if i=1 then z 1 else if i=2 then z 0 else z 1) = off d x t i := by
    intro i
    fin_cases i <;> rfl
  dsimp only [z,g] at norm
  have tr : 2*L 0 0+g*L 1 0+g*L 0 1+(g^2+2)*L 1 1 = trace d x t := by
    simp only [trace,L,g]; ring
  dsimp only [L,g] at tr
  have var (a b : ℝ) : a/(1-a)*b=a*b/(1-a) := by ring
  have move (a : ℝ) : d.dt^2/2*a=d.dt*d.dt*a/2 := by ring
  unfold stageOK reduced
  dsimp only
  simp only [psd,bordered,quadratic,move,var,Nat.cast_add]
  constructor
  · rintro ⟨⟨A,q⟩,r,⟨B,b⟩,⟨C,k⟩,s,⟨_,w⟩,signal,safe,m,n,l,u,v⟩
    refine ⟨⟨m,n⟩,⟨l,u⟩,v,?_,?_,?_,?_,fun i j => ⟨A i j,B i j⟩,C,q,r,k,s⟩
    · rintro ⟨h,g⟩; linarith [signal h g]
    · linarith
    · intro f y
      have h := w f y
      rw [← quadratic,minusId,cross,tr,pow_two] at h
      simpa only [norm] using h
    · intro f y
      rw [← pow_two,← cross]
      exact b f y
  · rintro ⟨⟨m,n⟩,⟨l,u⟩,v,signal,safe,w,b,A,C,q,r,k,s⟩
    refine ⟨⟨fun i j => (A i j).1,q⟩,r,⟨fun i j => (A i j).2,?_⟩,⟨C,k⟩,s,⟨?_,?_⟩,?_,?_,m,n,l,u,v⟩
    · intro f y; rw [cross,pow_two]; exact b f y
    · intro i j; simp only [shift,(A i j).1,eq_comm]
    · intro f y; rw [← quadratic,minusId,cross,tr,pow_two]; simpa only [norm] using w f y
    · intro h j; linarith [signal ⟨h,j⟩]
    · linarith

theorem law (d : GInput p) (x : Decision p) :
    (gold p).feasible d x ↔ (submitted p).feasible d (lift d x) := by
  constructor
  · rintro ⟨start,h⟩
    have good := fun t => (phase d x t).mp (h t)
    exact ⟨fun i => congrFun start i,fun t => (good t).1,fun t => (good t).2.1,
      fun t => (good t).2.2.1,fun t => (good t).2.2.2.1,fun t => (good t).2.2.2.2.1,
      fun _ _ => rfl,fun t => (good t).2.2.2.2.2.1,fun t => (good t).2.2.2.2.2.2.1,
      fun t => (good t).2.2.2.2.2.2.2⟩
  · rintro ⟨start,m,l,v,red,safe,_,a,b,c⟩
    exact ⟨funext start,fun t => (phase d x t).mpr
      ⟨m t,l t,v t,red t,safe t,a t,b t,c t⟩⟩

theorem price (d : GInput p) (x : Decision p) :
    (submitted p).value d (lift d x) = (gold p).value d x := by
  unfold submitted gold WholeReference.model
  dsimp only [lift]
  apply Finset.sum_congr rfl
  intro t _
  have same : (∑ i,∑ j, (d.gammaFour*d.covariance t i j - d.mean t i*d.mean t j)*x.Q t i j) =
      d.gammaFour*frob (d.covariance t) (x.Q t)-dot (d.mean t) (act (x.Q t) (d.mean t)) := by
    simp only [frob,quadratic,quad,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [Finset.sum_add_distrib,same]
  unfold dot frob
  ring
end Braking
open Braking
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨lift d x,(law d x).mp h,rfl,price d x⟩
  · intro d _ x h
    have q := restore d x h
    rw [← q] at h ⊢
    exact ⟨read d x,(law d _).mpr h,rfl,(price d _).symm⟩
end
#print axioms Braking.minusId
#print axioms Braking.restore
#print axioms Braking.phase
#print axioms Braking.price
#print axioms effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check Braking.minusId
#check Braking.restore
#check Braking.phase
#check Braking.price
#check effective
