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
namespace Fleet
open WholeReference Finset
variable {p : Parameter} {d : Input p}
def heads (x : Plan p) (k : Pair p) (i : Node p) :=
  enters x k i+bit (x.servedByDrone k i)
def balance (x : Plan p) (k : Pair p) (m : BitArc p) :=
  outFlow x.together k depot+outFlow m k depot=1 ∧
  inFlow x.together k terminal+inFlow m k terminal=1 ∧
  ∀ i,cust i → inFlow x.together k i+inFlow m k i=outFlow x.together k i+outFlow m k i
-- Off-arc variables and z at depots are zero extensions of sparse arrays.
def routes (d : Input p) (x : Plan p) :=
  (∀ k i j,¬arc i j → x.together k i j=false ∧ x.truck k i j=false ∧ x.drone k i j=false) ∧
  (∀ k i,¬cust i → x.servedByDrone k i=false) ∧
  (∀ k,balance x k x.truck ∧ balance x k x.drone ∧
    (∑ i,if i ≠ depot ∧ i ≠ terminal then heads x k i else 0) ≤ p.customers*bit (x.deploy k) ∧
    (∑ i,if i ≠ depot ∧ i ≠ terminal then d.demand i*heads x k i else 0) ≤ d.truckCap) ∧
  ∀ i,cust i → (∑ k,heads x k i)=1 ∧ (i ∉ d.eligible → (∑ k,enters x k i)=1) ∧
    (∑ k,outFlow x.drone k i) ≤ 1 ∧ (∑ k,inFlow x.drone k i) ≤ 1 ∧
    ∀ k,(i ∈ d.eligible → 2*bit (x.servedByDrone k i) ≤ inFlow x.drone k i+outFlow x.drone k i) ∧
      outFlow x.drone k i-bit (x.servedByDrone k i) ≤ outFlow x.truck k i ∧
      inFlow x.drone k i-bit (x.servedByDrone k i) ≤ inFlow x.truck k i
theorem roadOnly {x : Plan p} (hr : routes d x) (k : Pair p) (i : Node p) (h : i ∉ d.eligible) :
    x.servedByDrone k i=false := by
  by_cases hi : cust i
  · have g := (hr.2.2.2 i hi).1
    have t := (hr.2.2.2 i hi).2.1 h
    simp only [heads,sum_add_distrib,t] at g
    have b : bit (x.servedByDrone k i) ≤ ∑ l, bit (x.servedByDrone l i) :=
      single_le_sum (f:=fun l => bit (x.servedByDrone l i)) (fun _ _ => by simp [bit];split <;>norm_num)
        (mem_univ k)
    cases e : x.servedByDrone k i
    · rfl
    · rw [e,show bit true = 1 from rfl] at b; exfalso;linarith
  exact hr.2.1 k i hi
theorem routesEq (hd : (gold p).accepts d) (x : Plan p) : routes d x ↔ routing d x := by
  have wt (k : Pair p) : (∑ i,if i ≠ depot ∧ i ≠ terminal then d.demand i*heads x k i else 0) =
      ∑ i,if i ≠ depot ∧ i ≠ terminal then heads x k i*d.demand i else 0 := by
    apply sum_congr rfl;intro i _; rw [mul_comm]
  constructor
  · intro h
    refine ⟨h.1,roadOnly h,?_,?_⟩
    · intro k
      obtain ⟨a,b,g,r⟩ := h.2.2.1 k
      rw [wt] at r
      refine ⟨?_,g,r⟩
      intro mode hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl
      · exact a
      · exact b
    · intro i hi
      obtain ⟨a,_,c,b,e⟩ := h.2.2.2 i hi
      exact ⟨a,b,c,fun k => ⟨(e k).1,(e k).2.2,(e k).2.1⟩⟩
  · intro h
    refine ⟨h.1,fun k i hi => h.2.1 k i (fun e => hi (hd.1 i e)),?_,?_⟩
    · intro k
      obtain ⟨m,g,r⟩ := h.2.2.1 k
      rw [wt]
      exact ⟨m _ (by simp),m _ (by simp),g,r⟩
    · intro i hi
      obtain ⟨a,b,c,e⟩ := h.2.2.2 i hi
      refine ⟨a,?_,c,b,fun k => ⟨(e k).1,(e k).2.2,(e k).2.1⟩⟩
      intro t
      simpa only [show ∀ k,x.servedByDrone k i=false from fun k => h.2.1 k i t,
        bit,Bool.false_eq_true,if_false,add_zero] using a

def linkTime (d : Input p) (x : Decision p) (s : Scenario p) (k : Pair p) (i j : Node p) :=
  let m := d.bigM
  let a := bit (x.drone k i j)
  let outT := outFlow x.truck k i
  let inD := fliesIn d x.toPlan k i
  let outD := fliesOut d x.toPlan k i
  let air := flyTime d i j
  let road := d.road i j/d.speed s i j
  let start := x.serve s i + d.service i
  let ready := x.ready s k i + d.retrieve
  let wait := x.waiting s k i
  (i ∈ d.eligible → within (x.droneTime s k j) (x.serve s i+d.airService i+air) (m*(2-a-bit (x.servedByDrone k i)))) ∧
  (j ∈ d.eligible → within (x.droneTime s k j) (ready+d.launch+air) (m*(3-outT-a-inD)) ∧
                    within (x.droneTime s k j) (start+d.launch+air) (m*(2-outT-a+inD))) ∧
  within (x.truckTime s k j) (ready+wait+road+d.launch*outD)
    (m*(2-bit (x.together k i j)-bit (x.truck k i j)-inD)) ∧
  within (x.truckTime s k j) (start+wait+road+d.launch*outD)
    (m*(1-bit (x.together k i j)-bit (x.truck k i j)+inD))
theorem timeEq (d : Input p) (x : Decision p) (s : Scenario p) (k : Pair p) (i j : Node p) :
    linkTime d x s k i j ↔ timing d x s k i j := by
  simp only [linkTime,timing,← sub_sub]
  rw [show ∀ a b c e : ℝ,a+b+c+e=a+e+b+c by intros;ring]
  simp only [add_assoc,add_comm,add_left_comm]

def bill (d : Input p) (x : Decision p) :=
  (∑ k, ((∑ i,∑ j,if arc i j then d.roadCost*d.road i j*(bit (x.together k i j)+bit (x.truck k i j))+
    d.airCost*flyTime d i j*bit (x.drone k i j) else 0) +
    (∑ i∈d.eligible,d.airCost*d.airService i*bit (x.servedByDrone k i)) + d.fixedCost*bit (x.deploy k))) +
    ((∑ s, ((∑ i, if i ≠ depot ∧ i ≠ terminal then d.earlyCost*x.early s i+d.lateCost*x.late s i else 0) +
      ∑ k,d.returnCost k*x.returnLate s k))/(p.extraScenarios+1 : Nat))
theorem cost (x : Decision p) (h : routes d x.toPlan) : bill d x = (gold p).value d x := by
  have off (k : Pair p) (i j : Node p) : (if arc i j then d.roadCost*d.road i j*
        (bit (x.together k i j)+bit (x.truck k i j))+d.airCost*flyTime d i j*bit (x.drone k i j) else 0)
      = d.roadCost*(d.road i j*(bit (x.together k i j)+bit (x.truck k i j)))+
        d.airCost*(bit (x.drone k i j)*flyTime d i j) := by
    by_cases a : arc i j
    · rw [if_pos a];ring
    obtain ⟨u,v,w⟩ := h.1 k i j a
    rw [if_neg a,u,v,w];simp [bit]
  simp only [bill,off]
  simp only [gold,model,cust,mul_add,mul_sum,sum_add_distrib,mul_assoc,add_assoc]
-- Sparse arrays are completed at unused indices. Payload and used energy at
-- the terminal can use the depot's entries; no active row refers to them.
theorem extendBoxes (cap : ℝ) (f : Node p → ℝ) (h : ∀ i,i≠terminal → box 0 (f i) cap) :
    ∃ g : Node p → ℝ,(∀ i,i≠terminal → g i=f i) ∧ ∀ i,box 0 (g i) cap := by
  have neq : (depot:Node p) ≠ terminal := by
    intro a
    have b : 0=(p.customers+1) := congrArg Fin.val a
    omega
  refine ⟨fun i => if i=terminal then f depot else f i,fun i hi => if_neg hi,?_⟩
  intro i; dsimp only; split
  · exact h depot neq
  · next ne => exact h i ne
def weights (d : Input p) (x : Decision p) (k : Pair p) :=
  (∀ i,box 0 (x.payload k i) d.droneCap ∧ box 0 (x.energy k i) d.battery ∧
    (i ≠ terminal → x.energy k i ≤ d.battery*(2-outFlow x.truck k i-fliesOut d x.toPlan k i))) ∧
  ∀ i j,arc i j →
    let a := bit (x.drone k i j)
    let r := d.bigM*(2-a-bit (x.servedByDrone k j))
    (j∈d.eligible → within (x.payload k j) (x.payload k i-d.demand j) r ∧
        within (x.energy k j) (x.energy k i+flyTime d i j+d.airService j) r) ∧
    (i∈d.eligible → x.payload k i ≤ d.bigM*(2-a-inFlow x.truck k j) ∧
      x.energy k i+flyTime d i j-d.bigM*(2-a-inFlow x.truck k j) ≤ d.battery)
theorem resourcesEq (d : Input p) (x : Decision p) (k : Pair p) :
    weights d x k ↔ resources d x k := by
  simp only [weights,resources,sub_sub,add_comm]
def sync (d : Input p) (x : Decision p) (s : Scenario p) (i : Node p) :=
  let t := x.serve s i
  let e := x.early s i
  let l := x.late s i
  let a := bit (x.before s i)
  let b := bit (x.afterWindow s i)
  let m := d.bigM
  0 ≤ t ∧ (cust i → 0 ≤ e ∧ 0 ≤ l ∧ -(d.low i-t) ≤ m*(1-a) ∧ e ≤ m*a ∧
    box (d.low i-t) e (d.low i-t+m*(1-a)) ∧ -(t-d.high i) ≤ m*(1-b) ∧ l ≤ m*b ∧
    box (t-d.high i) l (t-d.high i+m*(1-b)) ∧ a+b ≤ 1) ∧
  ∀ k, let truck := x.truckTime s k i
       let drone := x.droneTime s k i
       let ready := x.ready s k i
       let h := bit (x.retrieval s k i)
       0 ≤ truck ∧ 0 ≤ drone ∧ 0 ≤ ready ∧ 0 ≤ x.waiting s k i ∧
       (i ∈ d.eligible → within t drone (m*(1-bit (x.servedByDrone k i)))) ∧
       (cust i → within t truck (m*(1-enters x.toPlan k i)) ∧
         drone-(truck+d.service i) ≤ m*(1-h) ∧ box 0 (ready-drone) (m*h) ∧
         box 0 (ready-(truck+d.service i)) (m*(1-h)))
theorem syncEq (d : Input p) (x : Decision p) (s : Scenario p) (i : Node p) :
    sync d x s i ↔ serviceTime d x s i := by
  have e (a b c : ℝ) : box 0 (a-b) c ↔ box b a (b+c) := by
    unfold box; constructor <;> rintro ⟨u,v⟩ <;> constructor <;>linarith
  simp only [sync,serviceTime,neg_sub,e,sub_sub]
def final (d : Input p) (x : Decision p) (s : Scenario p) (k : Pair p) :=
  let truck := ∑ i : Node p,if i≠depot ∧ i≠terminal then bit (x.together k i terminal)+bit (x.truck k i terminal) else 0
  0 ≤ x.returnLate s k ∧
    max (x.droneTime s k terminal-d.latest-d.bigM*(1-fliesIn d x.toPlan k terminal))
      (x.truckTime s k terminal-d.latest-d.bigM*(1-truck)) ≤ x.returnLate s k
theorem finalEq (d : Input p) (x : Decision p) (s : Scenario p) (k : Pair p) :
    final d x s k ↔ endDay d x s k := by simp only [final,endDay,max_le_iff]
def position (p : Parameter) (r : Pair p → Node p → ℕ) :=
  ∀ k i,cust i → 1 ≤ r k i ∧ r k i ≤ p.customers
theorem complete (p : Parameter) : position p (fun _ _ => 1) := by
  intro k i h
  have n := i.isLt
  have a : i.val ≠ 0 := fun e => h.1 (Fin.ext e)
  have b : i.val ≠ p.customers+1 := fun e => h.2 (Fin.ext e)
  change i.val < p.customers+2 at n
  exact ⟨le_rfl,by change 1 ≤ p.customers; omega⟩
def original (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Decision p × (Pair p → Node p → ℕ)
  accepts := fun _ => True
  feasible := fun d a => position p a.2 ∧ routes d a.1.toPlan ∧
    (∀ k,weights d a.1 k) ∧ (∀ s k i j,arc i j → linkTime d a.1 s k i j) ∧
    (∀ s i,sync d a.1 s i) ∧ ∀ s k,final d a.1 s k
  observe := fun _ a => a.1.toPlan
  value := fun d a => bill d a.1
  sense := .min
theorem law (hd : (gold p).accepts d) (x : Decision p) (r : Pair p → Node p → ℕ) :
    (original p).feasible d (x,r) ↔ position p r ∧ (gold p).feasible d x := by
  simp only [original,routesEq hd,resourcesEq,timeEq,syncEq,finalEq,gold,model]
end Fleet
open Fleet
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨(x,fun _ _ => 1),(law hd x _).mpr ⟨complete p,h⟩,rfl,cost x ((routesEq hd _).mpr h.1)⟩
  · rintro d hd ⟨x,r⟩ h
    exact ⟨x,((law hd x r).mp h).2,rfl,(cost x h.2.1).symm⟩
end
#print axioms Fleet.roadOnly
#print axioms Fleet.routesEq
#print axioms Fleet.timeEq
#print axioms Fleet.cost
#print axioms Fleet.extendBoxes
#print axioms Fleet.resourcesEq
#print axioms Fleet.syncEq
#print axioms Fleet.finalEq
#print axioms Fleet.complete
#print axioms effective


#check Fleet.roadOnly
#check Fleet.routesEq
#check Fleet.timeEq
#check Fleet.cost
#check Fleet.extendBoxes
#check Fleet.resourcesEq
#check Fleet.syncEq
#check Fleet.finalEq
#check Fleet.complete
#check effective
