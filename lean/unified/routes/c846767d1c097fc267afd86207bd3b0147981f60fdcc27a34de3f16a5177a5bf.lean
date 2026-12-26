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
set_option maxHeartbeats 1300000
namespace BusLoad
open scoped BigOperators
abbrev par : GParam := ⟨1,1,Unit⟩
def d : GInput par where
  period := 2
  routeLength := 2
  speed := 1
  alightTime := 1
  operationRate := 1
  timeLeft := fun _ => 0
  sparePosition := fun _ => 1
  scheduled := fun _ => 1
  reached := fun _ _ => 1
  occupancy := fun _ _ => 1
  passengerIntegral := fun _ _ => 1
  retirementIntegral := fun _ _ _ => 1
  deadhead := fun x y => min |x-y| (2-|x-y|)
  expectation := fun f => f ()
  continuation := fun _ n _ _ => 5 * n 0

def replace : GPlan par := ⟨fun _ _ => 1,fun _ => 1⟩
def idle : GPlan par := ⟨fun _ _ => 0,fun _ => 1⟩

theorem accepted : (gold par).accepts d := by
  norm_num [gold,WholeReference.model,par,d]

theorem both : (gold par).feasible d replace ∧ (submitted par).feasible d replace ∧
    (gold par).feasible d idle ∧ (submitted par).feasible d idle := by
  simp only [gold,WholeReference.model,submitted]
  norm_num [replace,idle,d,par,Fin.sum_univ_one]

/-- One occupied trip, no deadheading and a deterministic shock.
    The submission sends a zero passenger count to the continuation
    on replacement. Equation (30) passes the physical count. -/
theorem costs (x : GPlan par) :
    (gold par).value d x = 6 + 3*x.replacement 0 0 ∧
    (submitted par).value d x = 6 - 2*x.replacement 0 0 := by
  simp only [gold,WholeReference.model,submitted]
  norm_num [d,par,Fin.sum_univ_one]
  <;> constructor <;> ring

theorem reversal :
    (gold par).value d idle < (gold par).value d replace ∧
    (submitted par).value d replace < (submitted par).value d idle := by
  rw [(costs idle).1,(costs replace).1,(costs replace).2,(costs idle).2]
  norm_num [idle,replace]

theorem lower (x : GPlan par) (hx : (gold par).feasible d x) :
    6 ≤ (gold par).value d x := by
  rw [(costs x).1]
  rcases hx.2.1 0 0 with h|h <;> rw [h] <;> norm_num

theorem upper (x : GPlan par) (hx : (submitted par).feasible d x) :
    4 ≤ (submitted par).value d x := by
  rw [(costs x).2]
  rcases (hx.1.1 0).2.2.2.2 0 with h|h <;> rw [h] <;> norm_num

/-- Both minima are attained. Even a re-encoding of the public
    decisions cannot reconcile their different optimal values. -/
theorem optima :
    (gold par).accepts d ∧
    ((gold par).feasible d idle ∧ (gold par).value d idle = 6 ∧
      ∀ x, (gold par).feasible d x → 6 ≤ (gold par).value d x) ∧
    ((submitted par).feasible d replace ∧ (submitted par).value d replace = 4 ∧
      ∀ x, (submitted par).feasible d x → 4 ≤ (submitted par).value d x) := by
  refine ⟨accepted,⟨both.2.2.1,?_,lower⟩,both.2.1,?_,upper⟩
  · rw [(costs idle).1]
    norm_num [idle]
  · rw [(costs replace).2]
    norm_num [replace]

/-- Original row 12. Handoff uses the unretired mass plus the
    exogenous count for the entering bus. This particular epoch has
    one on-board passenger before the handoff. -/
def handoff (K : ℝ) (x : GPlan par) : ℝ :=
  let h := x.replacement 0 0
  (1-h) * d.occupancy () 0 + h * K

/-- In this deterministic state the other three state coordinates do
    not affect the continuation. Keep the original expectation, cost
    integrals, travel, operation time, and continuation from the instance. -/
def bellman (K : ℝ) (x : GPlan par) : ℝ :=
  d.expectation (fun w => d.passengerIntegral w 0 +
    x.replacement 0 0 * (d.operationRate *
      (d.deadhead (d.sparePosition 0) (d.scheduled 0) / d.speed +
       d.routeLength/(2*d.speed) + d.alightTime*d.occupancy w 0) +
       d.retirementIntegral w 0 0) +
    d.continuation (fun _ => 0) (fun _ => handoff K x)
      (fun _ => x.replacement 0 0 * 2) (fun _ => x.replacement 0 0))

theorem rawBranches (K : ℝ) (x : GPlan par) :
    bellman K x = (submitted par).value d x + 5*x.replacement 0 0*K ∧
    bellman K x = (gold par).value d x + 5*x.replacement 0 0*(K-1) := by
  rw [(costs x).1,(costs x).2]
  norm_num [bellman,handoff,d]
  <;> constructor <;> ring

theorem rawChoice :
    (∀ x, bellman 0 x = (submitted par).value d x) ∧
    (∀ x, bellman 1 x = (gold par).value d x) ∧
    (∀ K, bellman K replace = (gold par).value d replace ↔ K = 1) := by
  refine ⟨fun x => by simpa using (rawBranches 0 x).1,
    fun x => by simpa using (rawBranches 1 x).2,?_⟩
  intro K
  rw [(rawBranches K replace).2]
  simp [replace,sub_eq_zero]
end BusLoad

open BusLoad
theorem effective : ¬ PlanGraph.Equivalent (gold par) (submitted par) := by
  refine PlanGraph.candOnly d replace accepted both.2.1 ?_
  rintro ⟨y,hy,_,cost⟩
  have h := lower y hy
  rw [cost,optima.2.2.2.1] at h
  norm_num at h
namespace Transfers
open WholeReference
open scoped BigOperators
variable {p : Parameter} (d : Input p) (x : Plan p)
abbrev T (p : Parameter) := Fin p.nTrip
abbrev S (p : Parameter) := Fin p.nSpare
abbrev Census (p : Parameter) := p.Shock → T p → ℝ
def tripTime (m : S p) (n : T p) := d.deadhead (d.sparePosition m) (d.scheduled n) / d.speed
def covered := ∀ m n,x.replacement m n=1 → tripTime d m n ≤ (d.period:ℝ)
def hold (n : T p) := 1-∑ m,x.replacement m n
def rem (m : S p) := 1-∑ n,x.replacement m n
def delay (w : p.Shock) (n : T p) := hold x n * (d.scheduled n-d.reached w n)
def count (c : Census p) (w : p.Shock) (n : T p) := hold x n*d.occupancy w n + (∑ m,x.replacement m n)*c w n
def duration (w : p.Shock) (n : T p) := d.routeLength/(2*d.speed) + d.alightTime*d.occupancy w n
def nextTime (w : p.Shock) (m : S p) :=
  rem x m * max (d.timeLeft m-(d.period:ℝ)) 0 + ∑ n,x.replacement m n * duration d w n
def location (w : p.Shock) (m : S p) := ∑ n,x.replacement m n*d.reached w n
def cont (c : Census p) (w : p.Shock) :=
   d.continuation (delay d x w) (count d x c w) (nextTime d x w) (location d x w)
def retirement (m : S p) (n : T p) (w : p.Shock) :=
   d.operationRate * duration d w n + d.retirementIntegral w m n
def fare (m : S p) (n : T p) := d.operationRate/d.speed * d.deadhead (d.sparePosition m) (d.scheduled n)
def stage := ∑ n,(d.expectation (fun w => d.passengerIntegral w n) +
  ∑ m,x.replacement m n*(fare d m n + d.expectation (retirement d m n)))
def joint (c : Census p) := d.expectation (fun w => (∑ n,d.passengerIntegral w n) +
  (∑ m,∑ n,x.replacement m n * (d.operationRate * (tripTime d m n +
    (d.routeLength/2/d.speed + d.alightTime*d.occupancy w n)) + d.retirementIntegral w m n)) + cont d x c w)
structure Expect (d : Input p) where
  I : (p.Shock → ℝ) → Prop
  constant : ∀ a,I (fun _ => a)
  add : ∀ {f g},I f → I g → I (fun w => f w+g w)
  smul : ∀ a {f},I f → I (fun w => a * f w)
  ec : ∀ a,d.expectation (fun _ => a)=a
  ea : ∀ {f g},I f → I g → d.expectation (fun w => f w+g w) = d.expectation f+d.expectation g
  es : ∀ a {f},I f → d.expectation (fun w => a * f w) = a*d.expectation f
  pax : ∀ n,I (fun w => d.passengerIntegral w n)
  ret : ∀ m n,I (retirement d m n)
variable (E : Expect d)
theorem sumL {α : Type} (f : α → p.Shock → ℝ) (h : ∀ i,E.I (f i)) (a : Finset α) :
    E.I (fun w => ∑ i ∈ a,f i w) ∧ d.expectation (fun w => ∑ i ∈ a,f i w) =
    ∑ i ∈ a,d.expectation (f i) := by
  induction a using Finset.induction_on with
  | empty => simpa using And.intro (E.constant 0) (E.ec 0)
  | @insert i a hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨E.add (h i) ih.1,(E.ea (h i) ih.1).trans (congrArg (d.expectation (f i) + ·) ih.2)⟩
theorem eqStage (c : Census p) (hc : E.I (cont d x c)) :
    joint d x c = stage d x + d.expectation (cont d x c) := by
  let f := fun (m : S p) (n : T p) (w : p.Shock) => x.replacement m n *
    (d.operationRate * (tripTime d m n + (d.routeLength/2/d.speed + d.alightTime*d.occupancy w n)) +
      d.retirementIntegral w m n)
  have eq (m n) : f m n = fun w => x.replacement m n * (fare d m n + retirement d m n w) := by
    funext w;dsimp only [f,fare,retirement,duration,tripTime];simp only [div_eq_mul_inv,mul_inv_rev];ring
  have i (m n) : E.I (f m n) := by rw [eq]; exact E.smul _ (E.add (E.constant _) (E.ret m n))
  have en (m n) : d.expectation (f m n) =
        x.replacement m n*(fare d m n + d.expectation (retirement d m n)) := by
    rw [eq,E.es _ (E.add (E.constant _) (E.ret m n)),E.ea (E.constant _) (E.ret m n),E.ec]
  have h1 := sumL d E (fun n w => d.passengerIntegral w n) E.pax Finset.univ
  have h2 := fun m => sumL d E (f m) (i m) Finset.univ
  have h3 := sumL d E (fun m w => ∑ n,f m n w) (fun m => (h2 m).1) Finset.univ
  unfold joint stage
  rw [E.ea (E.add h1.1 h3.1) hc,E.ea h1.1 h3.1,h1.2,h3.2,Finset.sum_add_distrib]
  simp_rw [fun m => (h2 m).2,en]
  rw [Finset.sum_comm (f:=fun m n => x.replacement m n*(fare d m n + d.expectation (retirement d m n)))]
theorem typed : (submitted p).value d x = joint d x (fun _ _ => 0) := by
  dsimp only [submitted,joint,cont,delay,count,nextTime,location,hold,rem,duration,tripTime]
  have u : d.routeLength/2/d.speed = d.routeLength/(2*d.speed) := by
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  simp only [mul_zero,add_zero,u]
  apply congrArg d.expectation
  funext w
  have re (m : S p) : (∑ n,x.replacement m n * (d.routeLength/(2*d.speed) + d.alightTime*d.occupancy w n)) +
      (1-∑ n,x.replacement m n)*max (d.timeLeft m-(d.period:ℝ)) 0 =
      (1-∑ n,x.replacement m n)*max (d.timeLeft m-(d.period:ℝ)) 0 +
      (∑ n,x.replacement m n * (d.routeLength/(2*d.speed) + d.alightTime*d.occupancy w n)) := add_comm _ _
  have k : count d x (fun _ _ => 0) w = fun n => hold x n*d.occupancy w n := by
    funext n;simp [count]
  rw [k]
  simp only [re]
  rfl
theorem feasible : (submitted p).feasible d x ↔ (gold p).feasible d x ∧ covered d x := by
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨⟨fun m => (a m).1,fun m => (a m).2.2.2.2,b,fun m =>
       ⟨(a m).2.2.2.1,(a m).2.1,(a m).2.2.1⟩⟩,c⟩
  · rintro ⟨⟨a,b,c,e⟩,u⟩
    exact ⟨⟨fun m => ⟨a m,(e m).2.1,(e m).2.2,(e m).1,b m⟩,c⟩,u⟩
theorem allCensus (c : Census p) (hc : E.I (cont d x c)) :
   ((gold p).feasible d x ∧ covered d x) ∧ stage d x + d.expectation (cont d x c) =
    joint d x c ↔ (submitted p).feasible d x := by
  simp only [feasible,eqStage d x E c hc,eq_self_iff_true,and_true]
theorem base : (gold p).value d x = stage d x + d.expectation (cont d x d.occupancy) := by
  have k : count d x d.occupancy = d.occupancy := by funext w n;unfold count hold;ring
  unfold cont;rw [k];rfl
def proper (p : Parameter) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with
    accepts := fun d => (gold p).accepts d ∧ ∃ E : Expect d,∀ x,E.I (cont d x (fun _ _ => 0))
    feasible := fun d x => (gold p).feasible d x ∧ covered d x
    value := fun d x => stage d x + d.expectation (cont d x (fun _ _ => 0))}
theorem direct : ∀ p, PlanGraph.Equivalent (proper p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    obtain ⟨e,he⟩ := hd.2
    exact ⟨x,(feasible d x).mpr h,rfl,(typed d x).trans (eqStage d x e _ (he x))⟩
  · intro d hd x h
    obtain ⟨e,he⟩ := hd.2
    exact ⟨x,(feasible d x).mp h,rfl,((typed d x).trans (eqStage d x e _ (he x))).symm⟩
theorem stream (a : ℕ → Plan p) (b : ℕ → Input p) (I : ∀ t, Expect (b t))
    (Z : ∀ t,(I t).I (fun _ => (0:ℝ))) :
    let baseCost := fun t => stage (b t) (a t)
    let rowCost := fun t => joint {b t with continuation := fun _ _ _ _ => 0} (a t) (fun _ _ => 0)
    baseCost = rowCost := by
  dsimp only
  funext t
  let d' := {b t with continuation := fun _ _ _ _ => 0}
  have h := eqStage d' (a t) (show Expect d' from
    ⟨(I t).I,(I t).constant,(I t).add,(I t).smul,(I t).ec,(I t).ea,(I t).es,(I t).pax,(I t).ret⟩)
    (fun _ _ => 0) (Z t)
  change _ = stage (b t) (a t) + (b t).expectation (fun _ => 0) at h
  rw [(I t).ec,add_zero] at h
  exact h.symm
end Transfers
end
#print axioms BusLoad.both
#print axioms BusLoad.reversal
#print axioms BusLoad.optima
#print axioms effective

#print axioms BusLoad.rawBranches
#print axioms BusLoad.rawChoice

#print axioms Transfers.allCensus
#print axioms Transfers.base
#print axioms Transfers.direct

#print axioms Transfers.stream

#check BusLoad.both
#check BusLoad.reversal
#check BusLoad.optima
#check effective
#check BusLoad.rawBranches
#check BusLoad.rawChoice
#check Transfers.allCensus
#check Transfers.base
#check Transfers.direct
#check Transfers.stream
