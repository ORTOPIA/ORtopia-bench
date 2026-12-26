import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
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
-- import Mathlib.Tactic.Tauto
open WholeReference
open scoped BigOperators
set_option maxHeartbeats 2700000
namespace SharedTrip
variable {p : GParam} (d : GInput p) (last : Fin p.nodes) (close : ℝ)
def table (prev : Fin p.nodes) (t : ℝ) (r : List (Fin p.orders)) (v : ℕ → ℝ) (z : ℝ) : Prop :=
  (r=[] → t + d.travel prev last ≤ z) ∧
  ∀ i : Fin r.length,
    0 ≤ v i.val ∧ v i.val ≤ d.due (r.get i) ∧
    (i.val=0 → t+d.travel prev (d.destination (r.get i)) ≤ v i.val) ∧
    (i.val+1=r.length → v i.val+d.travel (d.destination (r.get i)) last ≤ z) ∧
    ∀ j : Fin r.length, i.val+1=j.val →
      v i.val + d.travel (d.destination (r.get i)) (d.destination (r.get j)) ≤ v j.val
theorem getstep {α : Type} (a : α) (r : List α) (i : Fin r.length) :
    (a::r).get i.succ = r.get i := by cases i; rfl
theorem succeed (prev : Fin p.nodes) (t : ℝ) (a : Fin p.orders)
    (r : List (Fin p.orders)) (v : ℕ → ℝ) (z : ℝ) :
    table d last prev t (a::r) v z ↔ 0 ≤ v 0 ∧ v 0 ≤ d.due a ∧
    t+d.travel prev (d.destination a) ≤ v 0 ∧
    table d last (d.destination a) (v 0) r (fun i => v (i+1)) z := by
  simp only [table,List.length_cons,Fin.forall_fin_succ,List.get_cons_zero,getstep,
    Fin.val_zero, Fin.val_succ,Nat.succ.injEq, Nat.succ_ne_zero,Nat.zero_add,
    Nat.add_one, List.cons_ne_nil,false_implies,true_implies,and_true,true_and,
    Nat.zero_ne_add_one,List.length_eq_zero]
  <;> simp only [show (0 = r.length) ↔ r=[] from eq_comm.trans List.length_eq_zero,
    show ∀ i : Fin r.length, (0 = i.val) ↔ (i.val=0) from fun _ => eq_comm,
    forall_and,and_assoc,and_left_comm,and_comm]
theorem seq (prev : Fin p.nodes) (t : ℝ) (r : List (Fin p.orders)) :
    canFinish d last close prev t r ↔
      ∃ v z, 0 ≤ z ∧ z ≤ close ∧ table d last prev t r v z := by
  induction r generalizing prev t with
  | nil =>
    simp only [canFinish,table,List.length_nil,IsEmpty.forall_iff,true_implies,and_true]
    constructor
    · rintro ⟨v,a,b,c⟩
      exact ⟨fun _ => 0,v,a,c,b⟩
    · rintro ⟨v,z,a,b,c⟩
      exact ⟨z,a,c,b⟩
  | cons a r ih =>
    rw [canFinish]
    constructor
    · rintro ⟨u,ho,ht,hu,next⟩
      obtain ⟨v,z,hz,hc,h⟩ := (ih _ _).mp next
      exact ⟨fun n => Nat.casesOn n u v,z,hz,hc,(succeed _ _ _ _ _ _ _ _).mpr ⟨ho,hu,ht,h⟩⟩
    · rintro ⟨v,z,hz,hc,h⟩
      obtain ⟨ho,hu,ht,next⟩ := (succeed _ _ _ _ _ _ _ _).mp h
      exact ⟨v 0,ho,ht,hu,(ih _ _).mpr ⟨_,z,hz,hc,next⟩⟩
def indexed (r : List (Fin p.orders)) (cap : ℕ) (op : ℝ) :=
  r.length ≤ cap ∧ r.Nodup ∧ (0 < r.length →
  ∃ t : ℝ, ∃ v : ℕ → ℝ, ∃ z : ℝ, 0 ≤ t ∧ op ≤ t ∧ 0 ≤ z ∧ z ≤ close ∧
  ∀ i : Fin r.length, d.ready (r.get i) ≤ t ∧
    0 ≤ v i.val ∧ v i.val ≤ d.due (r.get i) ∧
    (i.val=0 → t+d.travel d.warehouse (d.destination (r.get i)) ≤ v i.val) ∧
    (i.val+1=r.length → v i.val+d.travel (d.destination (r.get i)) last ≤ z) ∧
    ∀ j : Fin r.length, i.val+1=j.val →
      v i.val + d.travel (d.destination (r.get i)) (d.destination (r.get j)) ≤ v j.val)
theorem mapRoute (r : List (Fin p.orders)) (cap : ℕ) (op : ℝ) :
    routeOk d r cap op close last ↔ indexed d last close r cap op := by
  constructor
  · rintro (rfl|⟨nd,l,t,ht,o,ready,ok⟩)
    · simp [indexed]
    obtain ⟨v,z,hz,hc,h⟩ := (seq _ _ _ _ _ _).mp ok
    exact ⟨l,nd,fun _ => ⟨t,v,z,ht,o,hz,hc,fun i => ⟨ready _ (List.get_mem _ _ i.isLt),h.2 i⟩⟩⟩
  · rintro ⟨l,nd,cond⟩
    by_cases h : r=[]
    · exact .inl h
    obtain ⟨t,v,z,ht,o,hz,hc,pts⟩ := cond (List.length_pos.mpr h)
    refine .inr ⟨nd,l,t,ht,o,?_,(seq _ _ _ _ _ _).mpr ⟨v,z,hz,hc,fun e => (h e).elim,fun i => (pts i).2⟩⟩
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact (pts i).1
theorem occurs (r : List (Fin p.orders)) (nd : r.Nodup) (a : Fin p.orders) :
    ((r.count a : ℕ) : ℝ) = if ∃ i, r.get i = a then 1 else 0 := by
  simp only [← List.mem_iff_get]
  by_cases h : a ∈ r
  · have e : r.count a = 1 := by
      induction r with
      | nil => simp at h
      | cons b r ih =>
        obtain ⟨n,m⟩ := List.nodup_cons.mp nd
        by_cases eq : a = b
        · subst b
          simp [List.count_eq_zero_of_not_mem n]
        · have ha : a ∈ r := (List.mem_cons.mp h).resolve_left eq
          simpa [List.count_cons,eq,Ne.symm eq] using ih m ha
    simp [h,e]
  · simp [h,List.count_eq_zero_of_not_mem h]
def fare (c : Fin p.nodes → Fin p.nodes → ℝ) (prev : Fin p.nodes) (r : List (Fin p.orders)) :=
  ∑ i : Fin r.length, ((if i.val=0 then c prev (d.destination (r.get i)) else 0) +
    (if i.val+1=r.length then c (d.destination (r.get i)) last else 0) +
    ∑ j : Fin r.length, if i.val+1=j.val then c (d.destination (r.get i)) (d.destination (r.get j)) else 0)
theorem fares (c : Fin p.nodes → Fin p.nodes → ℝ) (prev : Fin p.nodes)
    (r : List (Fin p.orders)) (pos : 0 < r.length) :
    fare d last c prev r = costAlong d c last prev r := by
  induction r generalizing prev with
  | nil => simp at pos
  | cons a r ih =>
    cases r with
    | nil => simp [fare, costAlong, Fin.sum_univ_succ]
    | cons b r =>
      rw [costAlong,← ih _ (by simp)]
      simp only [fare,List.length_cons, Fin.sum_univ_succ,List.get_cons_zero,getstep,
        Fin.val_zero, Fin.val_succ, Nat.succ.injEq, Nat.succ_ne_zero,Nat.zero_add,
        Nat.add_one, Nat.zero_ne_add_one,ite_false,ite_true,Finset.sum_const_zero,add_zero,zero_add]
      <;> ring
end SharedTrip
open SharedTrip
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  have both (d : GInput p) (x : GPlan p) : (gold p).feasible d x ↔ (submitted p).feasible d x := by
    simp only [gold, WholeReference.model, feasible, mapRoute,submitted]
    constructor
    · rintro ⟨car,truck,cov⟩
      refine ⟨car,truck,fun i => ?_⟩
      have h := congrArg (fun v : ℕ => (v:ℝ)) (cov i)
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sum,fun j => occurs _ (car j).2.1 i,fun j => occurs _ (truck j).2.1 i] at h
      exact h
    · rintro ⟨car,truck,cov⟩
      refine ⟨car,truck,fun i => ?_⟩
      apply Nat.cast_injective (R:=ℝ)
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sum,fun j => occurs _ (car j).2.1 i,fun j => occurs _ (truck j).2.1 i]
      exact cov i
  have eq (d : GInput p) (x : GPlan p) : (gold p).value d x = (submitted p).value d x := by
    dsimp only [gold, WholeReference.model, objective,submitted]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro s _
    · change _ = if 0 < (x.privateRoute s).length then d.detourRate * (d.toWarehouse s + fare d (d.personalEnd s) (d.carCost s) d.warehouse (x.privateRoute s) - d.directCost s) + d.orderRate * (x.privateRoute s).length else 0
      cases e : x.privateRoute s with
      | nil => simp
      | cons a r => simp only [fares _ _ _ _ _ (show 0 < (a::r).length from Nat.succ_pos _),List.isEmpty_cons,Bool.false_eq_true,ite_false,if_pos (show 0 < (a::r).length from Nat.succ_pos _)]
    · change _ = if 0 < (x.fleetRoute s).length then fare d d.returnDepot (d.fleetCost s) d.warehouse (x.fleetRoute s) + d.fixed s else 0
      cases e : x.fleetRoute s with
      | nil => simp
      | cons a r => simp only [fares _ _ _ _ _ (show 0 < (a::r).length from Nat.succ_pos _),List.isEmpty_cons,Bool.false_eq_true,ite_false,if_pos (show 0 < (a::r).length from Nat.succ_pos _)]
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨x,(both d x).mp h,rfl,(eq d x).symm⟩
  · exact fun d _ x h => ⟨x,(both d x).mpr h,rfl,eq d x⟩
end
#print axioms SharedTrip.seq
#print axioms SharedTrip.fares
#print axioms fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check SharedTrip.seq
#check SharedTrip.fares
#check fullClaim
