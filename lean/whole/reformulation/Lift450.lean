open scoped BigOperators
namespace Lift450
open WholeReference
abbrev p : Parameter := ⟨1,1,0⟩
def d : Input p := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0, 0, fun _ _ => 0⟩
def x : Plan p := ⟨fun _ => 0, fun _ _ => 0⟩
theorem admitted : (gold p).accepts d := by
  norm_num [gold,model,legal,d,p]
theorem feasible : (gold p).feasible d x := by
  change WholeReference.rows d x
  simp [WholeReference.rows, d, x, WholeReference.next]
end Lift450
open Lift450
def scoreDifference : Pilot.Finding (∀ q, PlanGraph.Equivalent (gold q) (submitted q)) := by
  first
  | ortopia_try 300000 =>
    apply Pilot.Finding.different
    intro h
    have feasible : (submitted p).feasible d (x,1) := by
      exact ⟨Lift450.feasible, by norm_num [d,x]⟩
    refine PlanGraph.candOnly (a:=gold p) (b:=submitted p) d (x,1) admitted feasible ?_ (h p)
    rintro ⟨y,_,hy,hv⟩
    change y = x at hy
    subst y
    change (gold p).value d x = (1:ℝ) at hv
    simp [gold,WholeReference.model,d,x] at hv
  | exact .unknown
def scoreGap : Pilot.Finding ((gold p).sense = .min ∧ (submitted p).sense = .min ∧
    (gold p).accepts d ∧ (gold p).feasible d x ∧
    ∀ y, (submitted p).feasible d y → (gold p).value d x < (submitted p).value d y) := by
  first
  | ortopia_try 350000 =>
    apply Pilot.Finding.equivalent
    refine ⟨rfl,rfl,admitted,feasible,?_⟩
    intro y hy
    have rows : WholeReference.rows d y.1 := hy.1
    have bound := rows 0 (fun _ => 0) ∅ (fun _ => Nat.zero_le _) (by simp)
    have eq : y.2 = (gold p).value d y.1 + 1 := hy.2
    norm_num [d,WholeReference.next,p,Fin.sum_univ_one] at bound
    have val (z : WholeReference.Plan p) : (gold p).value d z = z.offset 0 := by
      change z.offset 0 + (∑ i : WholeReference.Leg p, z.marginal 0 i * (d.capacity i : ℝ)) = z.offset 0
      simp [d]
    change (gold p).value d x < y.2
    rw [eq, val y.1, val x]
    change (0:ℝ) < y.1.offset 0 + 1
    exact add_pos_of_nonneg_of_pos bound zero_lt_one
  | exact .unknown
end
#print axioms Lift450.admitted
#print axioms Lift450.feasible
#print axioms scoreDifference
#print axioms scoreGap
#reduce scoreDifference.status
#reduce scoreGap.status
