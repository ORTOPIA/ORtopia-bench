import PlanGraph
import Submission
import Mathlib.Tactic.NormNum
namespace ParcelPairs
open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {p : Parameter} {d : Input p}
structure Law (d : Input p) : Prop where
  diagonal : ∀ i, d.distance i i = 0
  symmetric : ∀ i j, d.distance i j = d.distance j i
  limit : 0 ≤ d.distanceLimit
theorem unit (b : Bool) : bit b ≤ 1 := by cases b <;> norm_num [bit]
theorem pairs (v : Law d) (x : Plan p) (h : (submitted p).feasible d x)
    (z : Zone p) (r : Robot p z) (i j : Parcel p) (hd : d.distance i j > d.distanceLimit) :
    bit (x.deliver i z r) + bit (x.deliver j z r) ≤ 1 := by
  by_cases hi : z = d.home i
  · by_cases hj : z = d.home j
    · rcases lt_trichotomy i j with lt|eq|gt
      · exact h.2.2.2.2.1 z r i j ⟨lt,hi.symm,hj.symm,hd⟩
      · subst j
        rw [v.diagonal] at hd
        exact False.elim (not_lt_of_ge v.limit hd)
      · rw [add_comm]
        rw [v.symmetric] at hd
        exact h.2.2.2.2.1 z r j i ⟨gt,hj.symm,hi.symm,hd⟩
    · rw [h.2.1 j z r hj,show bit false = 0 by rfl,add_zero]
      exact unit _
  · rw [h.2.1 i z r hi,show bit false = 0 by rfl,zero_add]
    exact unit _
theorem constraints (v : Law d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨count,assign,large,other,capacity,work,dist⟩
    exact ⟨assign,other,large,capacity,fun z r i j h => dist z r i j h.2.2.2,work,count⟩
  · intro h
    exact ⟨h.2.2.2.2.2.2,h.1,h.2.2.1,h.2.1,h.2.2.2.1,h.2.2.2.2.2.1,pairs v x h⟩
theorem billing (x : Plan p) (h : (submitted p).feasible d x) (i : Parcel p) :
    (∑ z, ∑ r, bit (x.deliver i z r)) = ∑ r, bit (x.deliver i (d.home i) r) := by
  rw [Finset.sum_eq_single (d.home i)]
  · intro z _ he
    exact Finset.sum_eq_zero (fun r _ => by rw [h.2.1 i z r he]; rfl)
  · simp
theorem objective (x : Plan p) (h : (submitted p).feasible d x) :
    (model p).value d x = (submitted p).value d x := by
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => billing x h i)
  dsimp only [model,cost,submitted]
  rw [e]
  simp only [add_assoc]
  rfl
theorem full (d : Input p) (_ok : (model p).accepts d) (v : Law d) (y : Plan p) (value : Value p) :
    Reachable (model p) d y value ↔ Reachable (submitted p) d y value := by
  constructor
  · rintro ⟨x,h,hy,hv⟩
    have h' := (constraints v x).mp h
    exact ⟨x,h',hy,(objective x h').symm.trans hv⟩
  · rintro ⟨x,h,hy,hv⟩
    exact ⟨x,(constraints v x).mpr h,hy,(objective x h).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨1,1,fun _ => 1⟩
  let data : Input q := ⟨fun _ => 0,fun _ => 0,fun _ => 0,1,1,fun _ _ => 1,0,1,1,1,1,1,1⟩
  let x : Plan q := ⟨fun _ => false,fun _ _ _ => true,fun _ _ => true,1⟩
  refine PlanGraph.candOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · trivial
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro _i
      change (0:ℝ) + (∑ _r : Fin 1, (1:ℝ)) = 1
      simp
    · intro i z r hn
      exact False.elim (hn (Subsingleton.elim (α := Fin 1) z _))
    · intro i ht
      norm_num [data] at ht
    · intro z r
      have e : z = (0:Fin 1) := Subsingleton.elim _ _
      subst z
      norm_num [data,q,x,Parcel]
    · rintro z r i j ⟨hlt,_⟩
      exact False.elim (hlt.ne (Subsingleton.elim (α := Fin 1) i j))
    · norm_num [data,q,x,Parcel,Zone,Robot]
    · exact le_rfl
  · rintro ⟨z,hz,hp,_⟩
    change z = x at hp
    subst z
    have invalid := hz.2.2.2.2.2.2 0 0 0 0 (by change (1:ℝ) > 0; norm_num)
    norm_num [bit,x] at invalid
end
end ParcelPairs
#print axioms ParcelPairs.unit
#print axioms ParcelPairs.pairs
#print axioms ParcelPairs.constraints
#print axioms ParcelPairs.billing
#print axioms ParcelPairs.objective
#print axioms ParcelPairs.full
#print axioms ParcelPairs.separation
