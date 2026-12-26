import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.PseudoMetric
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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Topology.MetricSpace.PseudoMetric
open WholeReference
open scoped BigOperators
namespace ParcelService
variable {p : GParam}
private theorem graphBitLe (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ℝ) else 0) ≤ (if Q then (1 : ℝ) else 0)) ↔ (P → Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [p, q]

private theorem graphIndicator01 (P : Prop) [Decidable P] :
    ((if P then (1 : ℝ) else 0) = 0 ∨ (if P then (1 : ℝ) else 0) = 1) := by
  by_cases h : P <;> simp [h]

/-- With arbitrary diagonal entries only parcels actually assigned to
    robots can witness a discrepancy. No condition on data is imposed. -/
def DiagonalOK (d : Input p) (x : Plan p) : Prop :=
  ∀ i z r, x.deliver i z r = true → d.distance i i ≤ d.distanceLimit

theorem exactFeas (d : Input p) (x : Plan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x ∧ DiagonalOK d x := by
  change (gradingModel p).feasible d x ↔ actual_constraint p d x ∧ DiagonalOK d x
  rw [cover_constraint]
  have reduce (off : gold3 p d x) :
      (gold1 p d x ↔ sub4 p d x) ∧ (gold4 p d x ↔ sub5 p d x) := by
    have zone (i : Parcel p) :
        (∑ z, ∑ r, bit (x.deliver i z r)) = ∑ r, bit (x.deliver i (d.home i) r) := by
      apply Finset.sum_eq_single (d.home i)
      · intro z _ hz
        simp [fun r => off i z r hz, bit]
      · simp
    have projected (z : Zone p) (r : Robot p z) (i : Parcel p) :
        (if d.home i = z then bit (x.deliver i z r) else 0) = bit (x.deliver i z r) := by
      by_cases e : d.home i = z
      · rw [if_pos e]
      · simp [e,off i z r (Ne.symm e),bit]
    constructor
    · constructor
      · intro h i
        change bit (x.truck i) + (∑ z, ∑ r, bit (x.deliver i z r)) = 1
        rw [zone]
        exact h i _ rfl
      · intro h i z e
        subst z
        rw [← zone]
        exact h i
    · simp only [gold4, projected]
      rfl
  constructor
  · rintro ⟨fleet,one,oversize,off,cap,load,far⟩
    have capacity := (reduce off).2.mp cap
    refine ⟨⟨fleet,?_,?_,?_,(reduce off).1.mp one,capacity,
      fun i j z r h => far z r i j h.2,load⟩,?_⟩
    · intro i
      refine ⟨graphIndicator01 _,?_⟩
      apply (graphBitLe _ _).mpr
      exact oversize i
    · intro z r
      refine ⟨graphIndicator01 _,?_⟩
      cases x.enabled z r <;> norm_num
    · intro i z r
      refine ⟨graphIndicator01 _,(graphBitLe _ _).mpr ?_,(graphBitLe _ _).mpr ?_⟩
      · intro hi
        by_contra n
        rw [off i z r (Ne.symm n)] at hi
        contradiction
      · intro hi
        by_contra he
        have up := capacity z r
        rw [if_neg he, mul_zero] at up
        have diff := nativeSumNonnegative (n := p.parcels) (f := fun j =>
          (if x.deliver j z r then (1:ℝ) else 0) - (if j = i then 1 else 0)) (by
            intro j
            by_cases h : j = i
            · subst j; simp [hi]
            · simp only [if_neg h, sub_zero]
              split <;> norm_num)
        rw [Finset.sum_sub_distrib] at diff
        have single : (∑ j, if j = i then (1:ℝ) else 0) = 1 := by simp
        rw [single] at diff
        linarith
    · intro i z r used
      by_contra hk
      have bad := far z r i i (lt_of_not_ge hk)
      norm_num [bit,used] at bad
  · rintro ⟨⟨fleet,truck,_,links,one,capacity,far,load⟩,diag⟩
    have off : gold3 p d x := by
      intro i z r hz
      exact Bool.eq_false_iff.mpr (fun h => hz ((graphBitLe _ _).mp (links i z r).2.1 h).symm)
    refine ⟨fleet,(reduce off).1.mpr one,fun i => (graphBitLe _ _).mp (truck i).2,
      off,(reduce off).2.mpr capacity,load,?_⟩
    intro z r i j h
    by_cases ne : i = j
    · subst j
      have unused : x.deliver i z r = false :=
        Bool.eq_false_iff.mpr (fun hi => (not_lt_of_ge (diag i z r hi)) h)
      norm_num [bit,unused]
    · exact far i j z r ⟨ne,h⟩

theorem costEq (d : Input p) (x : Plan p) :
    (gold p).value d x = (submitted p).value d x := by
  change (gradingModel p).value d x = actual_objective p d x
  rw [cover_objective]
  simp only [gold7,WholeReference.cost,bit,actual_objective,sub8,add_assoc]

theorem exactGraph (d : Input p) (x : Plan p) (v : ℝ) :
    PlanGraph.Reachable (gold p) d x v ↔
      PlanGraph.Reachable (submitted p) d x v ∧ DiagonalOK d x := by
  constructor
  · rintro ⟨y,hy,obs,val⟩
    change y = x at obs
    subst x
    obtain ⟨feas,diag⟩ := (exactFeas d y).mp hy
    exact ⟨⟨y,feas,rfl,(costEq d y).symm.trans val⟩,diag⟩
  · rintro ⟨⟨y,hy,obs,val⟩,diag⟩
    change y = x at obs
    subst x
    exact ⟨y,(exactFeas d y).mpr ⟨hy,diag⟩,rfl,(costEq d y).trans val⟩

/-- A necessary and sufficient test even for an arbitrary input matrix. -/
theorem criterion (d : Input p) :
    (∀ x v, PlanGraph.Reachable (gold p) d x v ↔
      PlanGraph.Reachable (submitted p) d x v) ↔
    ∀ x : Plan p, (submitted p).feasible d x → DiagonalOK d x := by
  constructor
  · intro h x hx
    exact ((exactGraph d x _).mp ((h x _).mpr
      ⟨x,hx,rfl,(rfl : (submitted p).value d x = _)⟩)).2
  · intro h x v
    rw [exactGraph]
    refine and_iff_left_of_imp ?_
    rintro ⟨y,hy,obs,_⟩
    change y = x at obs
    exact obs ▸ h y hy

/-- A public raw input can assign a positive self-distance exceeding
    the threshold. This is not a physical self-distance. -/
abbrev one : Parameter := ⟨1,1,fun _ => 1⟩
def bad : Input one := ⟨fun _ => 0,fun _ => 1,fun _ => 1,1,1,fun _ _ => 2,1,1,1,1,1,1,1⟩
def serve : Plan one := ⟨fun _ => false,fun _ _ _ => true,fun _ _ => true,1⟩

theorem unrestricted : ¬ PlanGraph.Equivalent (gold one) (submitted one) := by
  intro h
  have hf : (submitted one).feasible bad serve := by
    change actual_constraint one bad serve
    norm_num [actual_constraint,sub0,sub1,sub2,sub3,sub4,sub5,sub6,sub7,
      gradingModel,WholeReference.model,one,bad,serve,Fin.sum_univ_one]
    constructor
    · intro i
      rw [if_pos (Subsingleton.elim (0 : Fin 1) i)] <;> exact le_rfl
    · exact fun i j => Subsingleton.elim i j
  have hd := (criterion bad).mp (h.2 bad trivial) serve hf
  have t := hd 0 0 0 rfl
  norm_num [bad] at t

/-- Distances come from parcel locations in an arbitrary pseudometric
    space. Distinct parcels may have the same location. -/
def fromLocations {X : Type} [PseudoMetricSpace X] (d : Input p) (loc : Parcel p → X) :
    Input p := {d with distance := fun i j => dist (loc i) (loc j)}

theorem locations {X : Type} [PseudoMetricSpace X] (d : Input p) (loc : Parcel p → X)
    (h : 0 ≤ d.distanceLimit) (x : Plan p) (v : ℝ) :
    PlanGraph.Reachable (gold p) (fromLocations d loc) x v ↔
      PlanGraph.Reachable (submitted p) (fromLocations d loc) x v := by
  rw [exactGraph]
  refine and_iff_left ?_
  intro i _ _ _
  simpa only [fromLocations,dist_self] using h

/-- Completing only the previously missing diagonal leaves all given
    inter-parcel entries free, even when asymmetric. -/
def complete (d : Input p) : Input p :=
  {d with distance := fun i j => if i = j then 0 else d.distance i j}

theorem existing (d : Input p) (h : ∀ i, d.distance i i = 0) : complete d = d := by
  have eq : (fun i j => if i = j then (0:ℝ) else d.distance i j) = d.distance := by
    funext i j
    by_cases e : i = j
    · subst j; simp [h]
    · simp [e]
  unfold complete
  rw [eq]

def onCompleted (m : ModelJudge.Model (Input p) (Plan p) ℝ) :
    ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun d => m.Raw (complete d)
  accepts := fun d => 0 ≤ d.distanceLimit ∧ m.accepts (complete d)
  feasible := fun d => m.feasible (complete d)
  observe := fun d => m.observe (complete d)
  value := fun d => m.value (complete d)
  sense := m.sense
end ParcelService
open ParcelService

theorem effective (p : GParam) :
    PlanGraph.Equivalent (onCompleted (gold p)) (onCompleted (submitted p)) := by
  refine ⟨rfl,?_⟩
  intro d hd x v
  change PlanGraph.Reachable (gold p) (complete d) x v ↔
    PlanGraph.Reachable (submitted p) (complete d) x v
  rw [exactGraph]
  refine and_iff_left ?_
  intro i _ _ _
  simpa only [complete,if_true] using hd.1
end
#print axioms cover_input
#print axioms cover_constraint
#print axioms cover_objective
#print axioms ParcelService.exactFeas
#print axioms ParcelService.exactGraph
#print axioms ParcelService.criterion
#print axioms ParcelService.unrestricted
#print axioms ParcelService.locations
#print axioms ParcelService.existing
#print axioms effective

#check effective

#check cover_input
#check cover_constraint
#check cover_objective
#check ParcelService.exactFeas
#check ParcelService.exactGraph
#check ParcelService.criterion
#check ParcelService.unrestricted
#check ParcelService.locations
#check ParcelService.existing
#check effective
