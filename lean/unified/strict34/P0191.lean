import PlanGraph
import Submission
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 4800000
noncomputable section
open WholeReference
namespace Strict34
-- Two drones leave in a fixed order. Swapping the customer indices
-- reverses the direction of the launch precedence.
set_option maxHeartbeats 12000000
abbrev p : Parameter := ⟨2,0,2,0⟩
def d : Input p :=
  ⟨fun i => if i.val = 0 then ⟨1,by decide⟩ else ⟨2,by decide⟩,0,⟨3,by decide⟩,fun _ => false,fun _ _ => 0,fun _ _ _ _ => 0,
   fun _ _ _ _ => 1,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,10⟩
def x : Plan p :=
  ⟨fun s => if s.val = 0 then 0 else ⟨3,by decide⟩,fun i u s => decide (s.val = 0 ∧ i.val = u.val),
   fun i j _ => decide (i.val < j.val),fun s => s.val,fun _ => 1,fun _ => 1,
   fun i => i.val,fun _ => 0,fun _ => 0,1⟩
theorem job : ∀ i s, jobs x i s = if s.val = 0 then 1 else 0 := by
  simp only [jobs,p,Customer,Pos,Drone,x,Fin.sum_univ_succ]
  norm_num [bit,Fin.forall_fin_succ]
theorem off : ∀ i s, atPlace x (d.customerNode i) s = 0 := by
  simp only [p,Customer,x,d,Pos,atPlace]
  norm_num [Fin.forall_fin_succ,Fin.ext_iff]
theorem interval : ∀ s, intervalOk d x s := by
  have A (i : Node p) (s : Pos p) : atPlace x i s ≤ 1 := by
    unfold atPlace
    split <;> norm_num
  intro s
  have es : s = 0 := by
    apply Fin.ext
    have hh : s.val < 1 := s.isLt
    change s.val = 0
    omega
  subst s
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide
  · intro i j
    have eq : x.truckArrival (Fin.succ (0 : Interval p)) = 1 := by norm_num [x]
    rw [eq]
    change (1:ℝ)+0-10*(2-atPlace x i 0-atPlace x j 1) ≤ 1
    linarith [A i 0,A j 1]
  · simp only [job,off]
    norm_num [p,Customer,x,d,Fin.forall_fin_succ]
  · simp only [p,Customer,Drone,x,d]
    norm_num [bit,Fin.forall_fin_succ]
  · intro i k j
    have nonneg : (0:ℝ) ≤ 10*(3-jobs x j 0-atPlace x i 0-atPlace x k 1) := by
      have J : jobs x j 0 = 1 := by norm_num [job]
      linarith [A i 0,A k 1]
    have E : (∑ u, d.endurance i j k u * bit (x.fly j u 0)) = 1 := by
      simp only [d,one_mul]
      change jobs x j 0 = 1
      norm_num [job]
    have B : 0 ≤ x.droneDeparture j ∧ x.droneDeparture j ≤ 1 := by
      have h : j.val < 2 := j.isLt
      have u : j.val ≤ 1 := by omega
      constructor
      · exact Nat.cast_nonneg _
      · change (j.val:ℝ) ≤ 1
        exact_mod_cast u
    have a : x.droneArrival j = 1 := rfl
    have z : ∀ v, d.droneTime i j k v = 0 := fun _ => rfl
    have h : d.droneService j = 0 := rfl
    dsimp only
    rw [show (0:Interval p).castSucc = 0 from rfl,E,a,h]
    simp only [z,zero_mul,Finset.sum_const_zero,add_zero]
    exact ⟨(sub_le_self _ nonneg).trans B.2,(sub_le_self _ B.1).trans (le_add_of_nonneg_right nonneg)⟩
theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hd : (model p).accepts d := by
    simp only [model,d,p,Function.Injective,Customer]
    norm_num [Fin.forall_fin_succ,Fin.ext_iff]
  have hx : feasible d x := by
    simp only [feasible,interval,orderAt,visits,job,off]
    simp only [atPlace,d,x,p,Customer,Pos,Node,Drone,Interval,Fin.sum_univ_succ]
    simp only [Fin.ext_iff,Fin.lt_def]
    norm_num [bit,Fin.forall_fin_succ]
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = x at he
  subst y
  have bad := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 1 0
  change x.droneDeparture 0 ≥ x.droneDeparture 1 + d.launch (x.atNode 0) -
    d.bigM*(3-(bit (x.precedes 0 1 0)+jobs x 0 0+jobs x 1 0)) at bad
  simp only [job] at bad
  have b : bit (x.precedes 0 1 0) = 1 := rfl
  rw [b] at bad
  have e : x.droneDeparture 1 = 1 := by change ((1:ℕ):ℝ) = 1; norm_num
  rw [e] at bad
  norm_num [x,d,p] at bad

end Strict34
end
#print axioms Strict34.separate
