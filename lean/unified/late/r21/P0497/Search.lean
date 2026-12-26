import Submission
import PlanGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.SetIntegral
open WholeReference MeasureTheory
open scoped BigOperators
namespace InitialOverflow
noncomputable section
set_option maxRecDepth 6400
open Classical

-- Original manuscript, symbol I and rows init, stock, initialVisit, quantity.
-- The sole change here is the explicit index set T^+ on nonnegativity.
def manuscriptStock {p : Parameter} (d : Input p) (x : Plan p) (i : Node p) :=
  x.chosen i ∈ d.calendar i ∧ x.inventory i 0 = d.observed i ∧ (∀ t : Day p, 0 ≤ x.inventory i t.succ) ∧
  -d.observed i ≤ d.size i * (∑ k, bit (x.visit k 0 i)) ∧
  ∀ t : Day p,
    (∑ k, bit (x.visit k t i)) = (if t ∈ x.chosen i then 1 else 0) ∧
    ((x.target i t).isSome = true ↔ t ∈ x.chosen i) ∧ (∀ z, x.target i t = some z → z ∈ d.levels i) ∧
    x.inventory i t.succ = x.inventory i t.castSucc + (∑ k, x.quantity k t i) - d.mean i t ∧
    ∀ k, let m := d.size i * (if t.val = 0 then 2 else 1)
         let q := x.quantity k t i
         let v := bit (x.visit k t i)
         let delta := level x i t - x.inventory i t.castSucc
         0 ≤ q ∧ q ≤ m*v ∧ delta-m*(1-v) ≤ q ∧ q ≤ delta+d.size i*(1-v) ∧
           q ≤ x.load k t i ∧ x.load k t i ≤ d.capacity k
def manuscriptFeasible {p : Parameter} (d : Input p) (x : Plan p) :=
  0 ≤ x.minimum ∧ 0 ≤ x.maximum ∧ (∀ i ∈ d.bins, manuscriptStock d x i) ∧
  ∀ k, x.minimum ≤ (∑ t, x.lower k t) ∧ (∑ t, x.upper k t) ≤ x.maximum ∧ ∀ t, route d x k t
abbrev par : Parameter := ⟨1,4,0⟩
def data : Input par where
  bins := {1}
  dumps := {2}
  depots := {0,3}
  start := fun _ c => if c.val = 0 then {0} else {3}
  finish := fun _ _ => {3}
  accessible := fun _ _ _ => true
  levels := fun _ => {1}
  calendar := fun _ => {{0}}
  size := fun _ => 2
  observed := fun _ => -1
  mean := fun _ _ => 1
  distance := fun i j => if i.val < j.val then 1 else if i = j then 0 else 2
  time := fun _ _ _ => 1
  service := fun _ => 0
  early := fun _ => 0
  late := fun _ => 8
  capacity := fun _ => 3
  hours := fun _ _ => 8
  activate := fun _ => 1
  mileage := fun _ => 1
  wage := fun _ => 1
  overflowFee := fun _ => 1
  emergency := fun _ => 1
  detour := fun _ _ _ => 3
  fraction := 1
  joint := Measure.dirac (fun _ _ => 0)
  marginal := Measure.dirac 0
  finiteMarginal := inferInstance
def trip : Plan par where
  arc := fun _ _ i j => decide (i.val+1=j.val)
  visit := fun _ _ _ => true
  used := fun _ _ => true
  chosen := fun _ => {0}
  target := fun _ _ => some 1
  quantity := fun _ _ i => if i.val=1 then 2 else 0
  load := fun _ _ i => if i.val=1 then 2 else 0
  beginAt := fun _ _ i => i.val
  inventory := fun _ t => if t.val=0 then -1 else 0
  lower := fun _ _ => 3
  upper := fun _ _ => 3
  minimum := 3
  maximum := 3
theorem legal : domain data := by
  have push (i : Node par) (t : Day par) :
      Measure.map (fun ξ => ξ i t) data.joint = data.marginal := by
    change Measure.map (fun ξ : Errors par => ξ i t) (Measure.dirac (fun _ _ => 0)) = Measure.dirac 0
    exact Measure.map_dirac ((measurable_pi_apply t).comp (measurable_pi_apply i)) _
  refine ⟨by decide, ⟨0,by decide⟩, ?_, ?_, fun _ _ => rfl, ?_, by norm_num [data], by norm_num [data],
    by simp [data], by simp [data], by 
      change Integrable (fun x : ℝ => x) (Measure.dirac 0)
      apply (integrable_const (μ:=Measure.dirac (0:ℝ)) (0:ℝ)).congr
      simp [Filter.EventuallyEq,ae_dirac_eq], by simp [data], fun i _ t => push i t, ?_⟩
  · exact Finset.disjoint_left.mpr (by intro i; change i ∈ _ → i ∈ _ → False; fin_cases i <;> decide)
  · exact Finset.disjoint_left.mpr (by intro i; change i ∈ _ → i ∈ _ → False; fin_cases i <;> decide)
  · norm_num [data]
  · intro k t
    have eq : t.val = 0 := by exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t.isLt)
    simp [data,eq,Finset.subset_iff]
theorem road : route data trip 0 0 := by
  simp only [route, bit, hours, nodes, incoming, outgoing, trip, data, par, Node, Day, Fin.forall_fin_succ, Fin.sum_univ_succ, Finset.sum_singleton]
  have e : ((2 : Fin 3).succ) = (3:Fin 4) := rfl
  have h : (3:Fin 4).val = 3 := rfl
  have lo : (0:Fin 4) ≠ 3 := by decide
  have li : (1:Fin 4) ≠ 3 := by decide
  have lt : (2:Fin 4) ≠ 3 := by decide
  norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,e,h,lo,li,lt]
  all_goals try decide
theorem originalManuscriptWorks : manuscriptFeasible data trip := by
  refine ⟨by norm_num [trip],by norm_num [trip],?_,?_⟩
  · intro i hi
    have e : i=1 := by simpa [data] using hi
    subst i
    norm_num [manuscriptStock,data,trip,level,bit,Day,Truck,par,Fin.forall_fin_succ,Fin.sum_univ_succ]
  · intro k
    have e : k = 0 := Subsingleton.elim _ _
    subst k
    refine ⟨?_,?_,?_⟩
    · norm_num [trip, Day,par,Fin.sum_univ_succ]
    · norm_num [trip, Day,par,Fin.sum_univ_succ]
    · intro t
      have e : t = 0 := by apply Fin.ext; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t.isLt)
      rw [e]; exact road
theorem referenceInfeasible (x : Plan par) : ¬ feasible data x := by
  intro h
  have hs := h.2.2.1 1 (by simp [data])
  have hu := hs.2.2.1 0
  rw [hs.2.1] at hu
  norm_num [data] at hu
theorem witness : (model par).accepts data ∧ manuscriptFeasible data trip ∧
    ¬ ∃ x : Plan par, (model par).feasible data x :=
  ⟨legal,originalManuscriptWorks,fun ⟨x,h⟩ => referenceInfeasible x h⟩
#print axioms witness
end
end InitialOverflow
