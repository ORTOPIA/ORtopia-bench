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
open scoped BigOperators
set_option maxHeartbeats 3500000
theorem bitOrder (b a : Bool) :
    ((if b then 1 else 0 : Nat) ≤ if a then 1 else 0) ↔ (b=true → a=true) := by
  cases b <;> cases a <;> simp
theorem enabled {α : Type} [Fintype α] (b : Bool) (f : α → Bool) (q : α → Prop) [DecidablePred q] :
    ((if b then 1 else 0 : Nat) ≤ ∑ a, if q a then (if f a then 1 else 0) else 0) ↔
    (b=true → ∃ a, f a=true ∧ q a) := by
  let w : α → ℕ := fun a => if q a then (if f a then 1 else 0) else 0
  constructor
  · intro h hb
    by_contra hn
    have eq : ∀ a, w a = 0 := by
      intro a
      by_cases ha : q a
      · have hh : ¬f a=true := fun z => hn ⟨a,z,ha⟩
        simp [w,ha,hh]
      · simp [w,ha]
    change (if b then 1 else 0 : ℕ) ≤ ∑ a, w a at h
    simp [eq,hb] at h
  · intro h
    by_cases hb : b=true
    · obtain ⟨a,ha,qa⟩ := h hb
      have s : w a ≤ ∑ z, w z := Finset.single_le_sum
        (f:=w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      exact le_trans (by simp [hb,w,ha,qa]) s
    · simp [hb]
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  have both (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
      (gold p).feasible d x ↔ (submitted p).feasible d x := by
    have before := hd.2.2.2.2
    simp only [gold, WholeReference.model, feasible, submitted,Finset.sum_add_distrib]
    constructor
    · rintro ⟨mask,cost,s,l,f,switchLine,stop,pair,fleet,dem,cap,st⟩
      refine ⟨?_,cost,⟨s,l,f⟩,fun i => (bitOrder _ _).mpr (switchLine i),?_,?_,?_,dem,cap,st⟩
      · intro k i a b hn
        by_contra nz
        obtain ⟨u,v,w,z⟩ := mask k i a b (Nat.pos_of_ne_zero nz)
        have lt := before i a b u w
        exact hn ⟨u,w,v,z,fun eq => by subst b; exact lt_irrefl _ lt,lt⟩
      · intro j
        apply (enabled _ x.lineOn (fun i => d.fleetOf i = j)).mpr
        intro h
        obtain ⟨i,r,t⟩ := fleet j h
        exact ⟨i,t,r⟩
      · intro j
        exact (enabled _ x.lineOn (fun i => d.visits i j = true)).mpr (stop j)
      · intro i
        exact ⟨(enabled _ x.stopOn (fun j => d.board i j = true)).mpr (fun h => (pair i h).1),
          (enabled _ x.stopOn (fun j => d.alight i j = true)).mpr (fun h => (pair i h).2)⟩
    · rintro ⟨mask,cost,⟨s,l,f⟩,switchLine,fleet,stop,pair,dem,cap,st⟩
      refine ⟨?_,cost,s,l,f,fun i => (bitOrder _ _).mp (switchLine i),?_,?_,?_,dem,cap,st⟩
      · intro k i a b hp
        obtain ⟨u,v,w,z,_⟩ := not_not.mp (mt (mask k i a b) (Nat.ne_of_gt hp))
        exact ⟨u,w,v,z⟩
      · intro j
        exact (enabled _ x.lineOn (fun i => d.visits i j = true)).mp (stop j)
      · intro i h
        exact ⟨(enabled _ x.stopOn (fun j => d.board i j = true)).mp (pair i).1 h,
          (enabled _ x.stopOn (fun j => d.alight i j = true)).mp (pair i).2 h⟩
      · intro j h
        obtain ⟨i,t,r⟩ := (enabled _ x.lineOn (fun i => d.fleetOf i = j)).mp (fleet j) h
        exact ⟨i,r,t⟩
  have eq (d : GInput p) (x : GPlan p) (hx : (submitted p).feasible d x) :
      (submitted p).value d x = (gold p).value d x := by
    dsimp only [gold,WholeReference.model,submitted]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split
    · rfl
    · rename_i hn
      exact (hx.1 k l a b hn).symm
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    have h := (both d hd x).mp hx
    exact ⟨x,h,rfl,eq d x h⟩
  · exact fun d hd x hx => ⟨x,(both d hd x).mpr hx,rfl,(eq d x hx).symm⟩
end
#print axioms fullClaim


#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check fullClaim
