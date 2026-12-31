import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
open WholeReference PlanGraph Classical
open private bit from WholeReference
open scoped BigOperators
namespace ReturnDepot
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option linter.unusedVariables false
variable {n : Nat}

def decode (x : Plan n) : Plan n :=
  {x with wait := fun v => if v = finish n then 0 else x.wait v}

theorem retain (x : Plan n) :
    (decode x).take = x.take ∧ (decode x).time = x.time ∧
    (∀ v, v ≠ finish n → (decode x).wait v = x.wait v) ∧ (decode x).wait (finish n) = 0 :=
  ⟨rfl,rfl,fun v h => if_neg h,if_pos rfl⟩

theorem closed (d : Input n) (x : Plan n) (h : feasible d x) : decode x = x := by
  have z : x.wait (finish n) = 0 := h.2.2.2.2.2.2.1
  have e : (fun v => if v = finish n then 0 else x.wait v) = x.wait := by
    funext v
    by_cases he : v = finish n <;> simp [he,z]
  dsimp only [decode]
  rw [e]

theorem ceilTest (q c : ℝ) (m : Nat) (hc : 0 < c) :
    (∃ k : Nat, q/c ≤ k ∧ (k = 0 ∨ (k.pred : ℝ) < q/c) ∧ k ≤ m) ↔ q ≤ c * m := by
  rw [mul_comm,← div_le_iff hc]
  constructor
  · rintro ⟨k,h,_,le⟩
    exact le_trans h (by exact_mod_cast le)
  · intro h
    have ex : ∃ k : Nat, q/c ≤ k := ⟨m,h⟩
    refine ⟨Nat.find ex,Nat.find_spec ex,?_,Nat.find_min' ex h⟩
    by_cases eq : Nat.find ex = 0
    · exact .inl eq
    · exact .inr (lt_of_not_ge (Nat.find_min ex (Nat.pred_lt eq)))

def count {ι : Type} [Fintype ι] (f : ι → Bool) : Nat := ∑ i, if f i then 1 else 0

theorem castCount {ι : Type} [Fintype ι] (f : ι → Bool) :
    (count f : ℝ) = ∑ i, bit (f i) := by
  simp [count, Nat.cast_sum,bit,apply_ite (Nat.cast : Nat → ℝ)]

def cut (x : Plan n) (s : Finset (Fin n)) : Nat :=
  ∑ i ∈ s, ∑ v : Vertex n, if v ∉ s.image customer ∧ x.take (customer i) v = true then 1 else 0

theorem castCut (x : Plan n) (s : Finset (Fin n)) :
    (cut x s : ℝ) =
      ∑ i ∈ s, ∑ v : Vertex n, if v ∈ s.image customer then 0 else bit (x.take (customer i) v) := by
  simp only [cut,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v ∈ s.image customer <;> cases e : x.take (customer i) v <;> simp [h,e,bit]

theorem customerNe (i : Fin n) : customer i ≠ finish n := by
  intro he
  have e := congrArg Fin.val he
  dsimp only [customer,finish] at e
  omega

theorem startNe (n : Nat) : start n ≠ finish n := by
  intro he
  have e := congrArg Fin.val he
  dsimp only [start,finish] at e
  omega

theorem constraints (d : Input n) (ok : legal d) (x : Plan n) :
    (submitted n).feasible d x ↔ feasible d (decode x) := by
  let out := fun v => count (x.take v)
  let inc := fun v => count (fun u => x.take u v)
  have outEq (v : Vertex n) : (out v : ℝ) = ∑ u, bit (x.take v u) := castCount _
  have incEq (v : Vertex n) : (inc v : ℝ) = ∑ u, bit (x.take u v) := castCount _
  constructor
  · rintro ⟨ar,deg,⟨cap,fleet⟩,cuts,tw,time,wait,origin⟩
    refine ⟨ar,?_,?_,?_,?_,?_,(retain x).2.2.2,?_⟩
    · have h := (ceilTest (∑ i, d.demand i) d.capacity (out (start n)) ok.1).mp cap
      rw [outEq] at h
      exact h
    · have h : out (start n) ≤ d.fleet := fleet
      change (∑ u, bit (x.take (start n) u)) ≤ (d.fleet:ℝ)
      rw [← outEq]
      exact_mod_cast h
    · intro i
      have a : out (customer i) = 1 := (deg i).1
      have b : inc (customer i) = out (customer i) := (deg i).2
      dsimp only [decode]
      rw [← outEq,← incEq,b,a,Nat.cast_one]
      exact ⟨rfl,rfl⟩
    · intro s hs
      have h := (ceilTest (∑ i ∈ s, d.demand i) d.capacity (cut x s) ok.1).mp
        (cuts s (ne_of_gt (Finset.card_pos.mpr hs)))
      rw [castCut] at h
      exact h
    · intro v
      refine ⟨(tw v).1,(tw v).2,?_⟩
      by_cases he : v = finish n
      · rw [he,(retain x).2.2.2]
      · rw [(retain x).2.2.1 _ he]
        by_cases ho : v = start n
        · rw [ho]
          exact origin
        · have a : v.val ≠ n := fun hv => ho (Fin.ext hv)
          have b : v.val ≠ n+1 := fun hv => he (Fin.ext hv)
          exact wait ⟨v.val,by omega⟩
    · intro u v h
      rw [(retain x).2.2.1 _ (ok.2.2.2.2 u v h).2.1,mul_comm]
      exact time u v h
  · rintro ⟨ar,cap,fleet,deg,cuts,tw,_,time⟩
    refine ⟨ar,?_,⟨?_,?_⟩,?_,fun v => ⟨(tw v).1,(tw v).2.1⟩,?_,?_,?_⟩
    · intro i
      have r := deg i
      dsimp only [decode] at r
      rw [← outEq,← incEq] at r
      have a : out (customer i) = 1 := by exact_mod_cast r.1
      have b : inc (customer i) = out (customer i) := by exact_mod_cast r.2.symm
      exact ⟨a,b⟩
    · apply (ceilTest _ d.capacity (out (start n)) ok.1).mpr
      rw [outEq]
      exact cap
    · dsimp only [decode] at fleet
      rw [← outEq] at fleet
      have h : out (start n) ≤ d.fleet := by exact_mod_cast fleet
      exact h
    · intro s hs
      apply (ceilTest _ d.capacity (cut x s) ok.1).mpr
      rw [castCut]
      exact cuts s (Finset.card_pos.mp (Nat.pos_of_ne_zero hs))
    · intro u v h
      have a := time u v h
      rw [(retain x).2.2.1 _ (ok.2.2.2.2 u v h).2.1,mul_comm] at a
      exact a
    · intro i
      have a := (tw (customer i)).2.2
      rw [(retain x).2.2.1 _ (customerNe i)] at a
      exact a
    · have a := (tw (start n)).2.2
      rw [(retain x).2.2.1 _ (startNe n)] at a
      exact a

theorem cost (d : Input n) (x : Plan n) (h : (submitted n).feasible d x) :
    (submitted n).value d x = (model n).value d (decode x) := by
  dsimp only [submitted,model,decode]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases he : d.arc u v = true
  · rw [if_pos he]
    rfl
  · have hn := mt (h.1 u v) he
    simp [he,hn,bit]

abbrev refGraph (n : Nat) := model n
def candGraph (n : Nat) : ModelJudge.Model (Input n) (Plan n) (Value n) :=
  {submitted n with observe := fun _ x => decode x}
theorem operational (n : Nat) : Equivalent (refGraph n) (candGraph n) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    have e := closed d x hx
    have a := (constraints d ok x).mpr (by rw [e];exact hx)
    have c := cost d x a
    rw [e] at c
    exact ⟨x,a,e,c⟩
  · intro d ok x hx
    exact ⟨decode x,(constraints d ok x).mp hx,rfl,(cost d x hx).symm⟩

theorem separation : ¬ ∀ n, Equivalent (model n) (submitted n) := by
  intro h
  let p : GParam := 0
  let d : GInput p := ⟨fun _ _ => false, fun _ => 1, 1, 1, fun _ _ => 0, fun _ _ => 1,
    fun _ _ => 1, fun _ _ => 0, fun _ => 0, fun _ => 0⟩
  let x : (submitted p).Raw d := ⟨fun _ _ => false, fun _ => 0, fun _ => 1⟩
  refine candOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (h p)
  · norm_num [model,legal,p,d]
  · have emptyCard (s : Finset (Fin 0)) : s.card = 0 := by
      have he : s = ∅ := by ext i; exact Fin.elim0 i
      rw [he,Finset.card_empty]
    dsimp only [x,d,p,submitted]
    simp only [emptyCard]
    norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.forall_fin_succ]
  · rintro ⟨y,hy,hp,hv⟩
    change y = x at hp
    subst y
    have fixed : x.wait (finish p) = 0 := hy.2.2.2.2.2.2.1
    norm_num [x] at fixed
end
end ReturnDepot
#print axioms ReturnDepot.retain
#print axioms ReturnDepot.closed
#print axioms ReturnDepot.ceilTest
#print axioms ReturnDepot.castCount
#print axioms ReturnDepot.castCut
#print axioms ReturnDepot.constraints
#print axioms ReturnDepot.cost
#print axioms ReturnDepot.operational
#print axioms ReturnDepot.separation
