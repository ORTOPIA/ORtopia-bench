import WholeReference
import NativeTransfer
import NativeSubsets
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
open WholeReference
open private bit remaining previous prefixWeight from WholeReference
open scoped BigOperators Classical
namespace NativeProduction
noncomputable section
def next {n : Nat} (i j : Fin n) := i<j ∧ ¬∃ k,i<k ∧ k<j
theorem nextIff {n : Nat} (i j : Fin n) : next i j ↔ j.val=i.val+1 := by
  constructor
  · rintro ⟨h,hn⟩
    by_contra! neq
    exact hn ⟨⟨i.val+1,by omega⟩,by change i.val<i.val+1;omega,by change i.val+1<j.val;omega⟩
  · intro h
    refine ⟨by change i.val<j.val;omega,?_⟩
    rintro ⟨k,h1,h2⟩
    omega
def prior {p} (d : Input p) (x : Plan p) (i : N p) (t : T p) (s : S p) :=
  if ∃ j : T p,j<t then ∑ j,if next j t then x.inventory i j s else 0 else d.initialStock i
theorem previousEq {p} (d : Input p) (x : Plan p) (i : N p) (t : T p) (s : S p) :
    prior d x i t s=previous d x i t s := by
  classical
  by_cases h:t.val=0
  · have hn : ¬∃ j : T p,j<t := by rintro ⟨j,hj⟩;change j.val<t.val at hj;omega
    simp [prior,previous,h,hn]
  · let prev : T p := ⟨t.val-1,lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩
    have ex : ∃ j : T p,j<t := ⟨prev,by change t.val-1<t.val;omega⟩
    have one (j : T p) : next j t ↔ j=prev := by
      rw [nextIff,Fin.ext_iff];change t.val=j.val+1 ↔ j.val=t.val-1;omega
    simp [prior,previous,h,ex,one,prev]
theorem powers {n : Nat} (i j : Fin n) :
    (∏ k : Fin n,if i<k ∧ k≤j then (2:ℝ) else 1)=2^(j.val-i.val) := by
  classical
  rw [←Finset.prod_filter]
  have eqn : Finset.univ.filter (fun k=>i<k ∧ k≤j)=Finset.Ioc i j := by ext k;simp
  rw [eqn,Finset.prod_const,Fin.card_Ioc]
def weight {p} (x : Plan p) (k : K p) (j : I p) (t : T p) :=
  ∑ i : I p,if i≤j then (∏ a : I p,if i<a ∧ a≤j then (2:ℝ) else 1)*bit (x.visited i.succ k t) else 0
theorem weightEq {p} (x : Plan p) (k : K p) (j : I p) (t : T p) : weight x k j t=prefixWeight x k j t := by
  simp only [weight,prefixWeight,powers]
def groups (p : Parameter) := Finset (N p)→Prop
structure Table {p} (g : groups p) : Prop where
  valid : ∀ s,g s → 0∉s ∧ 2≤s.card
  pair : ∀ i j : N p,i≠0 → j≠0 → i≠j → g {i,j}
  extend : ∀ s i,g s → i≠0 → i∉s → g (insert i s)
theorem allCuts {p} (g : groups p) (h : Table g) (s : Finset (N p)) : g s ↔ 0∉s ∧ 2≤s.card := by
  refine ⟨h.valid s,?_⟩
  rintro ⟨no,sz⟩
  exact NativeSubsets.coverCustomerSubsets (fun i=>i≠0) g h.pair h.extend s
    (fun i hi eq=>no (eq ▸ hi)) sz
theorem fullTable (p : Parameter) : Table (p:=p) (fun s=>0∉s ∧ 2≤s.card) := by
  refine ⟨fun _ h=>h,?_,?_⟩
  · intro i j i0 j0 ij;simp [Ne.symm i0,Ne.symm j0,ij]
  · rintro s i ⟨h,sz⟩ ne ni
    refine ⟨by simp [Ne.symm ne,h],?_⟩
    rw [Finset.card_insert_of_not_mem ni];omega
theorem edgeCoding {p} {A : Type} (code : A→Edge p)
    (one : ∀ i j (lt : i<j),∃! a,code a=⟨(i,j),lt⟩) : Function.Bijective code := by
  have all (e : Edge p) : ∃! a,code a=e := one _ _ e.property
  exact ⟨fun a b h=>(all (code b)).unique h rfl,fun e=>(all e).exists⟩
def rows {p} (g : groups p) (d : Input p) (x : Plan p) : Prop :=
    (∀ t s, prior d x 0 t s + x.production t s = (∑ i, ∑ k, x.delivered i k t s) + x.inventory 0 t s ∧
      x.inventory 0 t s ≤ d.storageCap 0 ∧ 0 ≤ x.production t s ∧
      x.production t s ≤ min d.productionCap (∑ i, remaining d i t s) * bit (x.setup t)) ∧
    (∀ i t s, prior d x i.succ t s + (∑ k, x.delivered i k t s) + x.shortfall i t s =
      d.demand i t s + x.inventory i.succ t s ∧ x.inventory i.succ t s + d.demand i t s ≤ d.storageCap i.succ ∧
      0 ≤ x.shortfall i t s) ∧
    (∀ i t s, 0 ≤ x.inventory i t s) ∧
    (∀ k t s, (∑ i, x.delivered i k t s) ≤ d.vehicleCap * bit (x.visited 0 k t)) ∧
    (∀ i k t s, 0 ≤ x.delivered i k t s ∧ x.delivered i k t s ≤
      min (min (d.storageCap i.succ) d.vehicleCap) (remaining d i t s) * bit (x.visited i.succ k t)) ∧
    (∀ i : I p, ∀ t, (∑ k, bit (x.visited i.succ k t)) ≤ 1) ∧
    (∀ i k t, (∑ e : Edge p, if e.val.1 = i ∨ e.val.2 = i then (x.passes e k t : ℝ) else 0) =
      2 * bit (x.visited i k t)) ∧
    (∀ (group : Finset (N p)) j k t, g group → j ∈ group →
      (∑ e : Edge p, if e.val.1 ∈ group ∧ e.val.2 ∈ group then (x.passes e k t : ℝ) else 0) ≤
      (∑ i ∈ group, bit (x.visited i k t)) - bit (x.visited j k t)) ∧
    (∀ i : I p, ∀ k t, bit (x.visited i.succ k t) ≤ bit (x.visited 0 k t)) ∧
    (∀ e k t, ((x.passes e k t : Nat) ≤ if e.val.1 = 0 then 2 else 1) ∧ (e.val.1 ≠ 0 →
      (x.passes e k t : ℝ) ≤ bit (x.visited e.val.1 k t) ∧ (x.passes e k t : ℝ) ≤ bit (x.visited e.val.2 k t))) ∧
    (∀ k l : K p, next k l → ∀ t, bit (x.visited 0 l t) ≤ bit (x.visited 0 k t) ∧
      ∀ j : I p, weight x l j t ≤ weight x k j t)

theorem rowsIff {p} (g : groups p) (h : Table g) (d : Input p) (x : Plan p) :
    rows g d x ↔ (model p).feasible d x := by
  unfold rows model
  simp only [previousEq,nextIff,weightEq,allCuts g h,and_imp]
def nativeCost {p} (d : Input p) (x : Plan p) :=
  (∑ t,(d.setupCost*bit (x.setup t)+∑ k,∑ e,d.travelCost e*(x.passes e k t:ℝ)))+
    ∑ s,d.probability s*∑ t,(d.productionCost*x.production t s+
       ((∑ i,d.holdingCost i*x.inventory i t s)+∑ i,d.shortageCost i*x.shortfall i t s))
theorem sameCost {p} (d : Input p) (x : Plan p) : nativeCost d x=(model p).value d x := by
  unfold nativeCost
  change _=(∑ t,(d.setupCost*bit (x.setup t)+∑ e,∑ k,d.travelCost e*(x.passes e k t:ℝ)))+
    ∑ t,∑ s,d.probability s*((d.productionCost*x.production t s+
       (∑ i,d.holdingCost i*x.inventory i t s))+∑ i,d.shortageCost i*x.shortfall i t s)
  congr 1
  · apply Finset.sum_congr rfl;intro t _;rw [Finset.sum_comm (f:=fun k e=>d.travelCost e*(x.passes e k t:ℝ))]
  · simp only [Finset.mul_sum,add_assoc];rw [Finset.sum_comm]
def candidate {p} (g : groups p) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>Plan p
  accepts := (model p).accepts
  feasible := rows g
  observe := fun _ x=>x
  value := nativeCost
  sense := .min
theorem wholeCertificate {p} (g : groups p) (h : Table g) :
    ModelJudge.Equivalent (model p) (candidate g) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate g) (fun _ x=>x) (fun _ x=>x) rfl (fun _=>Iff.rfl)
  · intro d _ x hx;exact ⟨(rowsIff g h d x).mpr hx,rfl,sameCost d x⟩
  · intro d _ x hx;exact ⟨(rowsIff g h d x).mp hx,rfl,(sameCost d x).symm⟩
#print axioms wholeCertificate
#print axioms edgeCoding
#print axioms nextIff
#print axioms previousEq
#print axioms powers
#print axioms allCuts
#print axioms fullTable
end
end NativeProduction
