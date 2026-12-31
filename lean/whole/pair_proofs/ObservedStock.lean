import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
namespace ObservedStock
open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
abbrev W := ℕ → Bool
abbrev p : Parameter := ⟨W,1⟩
abbrev Mean := (W → ℝ) → ℝ
abbrev Lim := (ℕ → ℝ) → ℝ
abbrev Has := (ℕ → ℝ) → Prop
def supply (w : W) (t : ℕ) : ℝ := if w t then 2 else 1
def sell (w : W) (t : ℕ) : ℝ := if t = 1 then supply w 0 - 1 else 0
def d (E : Mean) (L : Lim) (H : Has) : Input p :=
  ⟨1,1,1,0,0,0,0,0,0,0,fun _ => 1,fun _ => 0,fun _ => 1,supply,fun _ _ _ => 0,E,L,H⟩
def policy : Plan p :=
  ⟨fun _ _ => 1,sell,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0⟩
variable (E : Mean) (L : Lim) (H : Has)
theorem legal : (model p).accepts (d E L H) := by
  norm_num [model,d,p,supply]
  intros
  split <;> norm_num
theorem sameState : (∀ t, policy.depot (fun _ => true) t = policy.depot (fun _ => false) t ∧
    policy.stock (fun _ => true) t = policy.stock (fun _ => false) t) ∧
    policy.sell (fun _ => true) 1 ≠ policy.sell (fun _ => false) 1 := by
  norm_num [policy,sell,supply]
theorem history (w z : W) (t : ℕ) (h : ∀ n < t, supply w n = supply z n) :
    sell w t = sell z t := by
  unfold sell
  by_cases ht : t = 1
  · subst t
    rw [h 0 (by decide)]
  · rw [if_neg ht,if_neg ht]
theorem permitted (e0 : E (fun _ => 0) = 0) (h0 : H (fun _ => 0)) :
    (submitted p).feasible (d E L H) policy := by
  dsimp only [submitted,policy,d,p]
  norm_num [Fin.sum_univ_one,e0,h0]
  all_goals repeat' apply And.intro
  all_goals first
    | (intro w z t h; apply history; simpa using h)
    | (intro w t; simp only [sell,supply]; split_ifs <;> norm_num)
theorem excluded : ¬(model p).feasible (d E L H) policy := by
  intro h
  exact sameState.2 (h.2.2.2.2.1 _ _ 1 (sameState.1 1)).1
theorem atEveryLaw (e0 : E (fun _ => 0) = 0) (h0 : H (fun _ => 0)) :
    ¬ Equivalent (model p) (submitted p) := by
  intro h
  refine PlanGraph.candOnly (a := model p) (b := submitted p) (d E L H)
    policy (legal E L H) (permitted E L H e0 h0) ?_ h
  rintro ⟨y,hy,hp,_⟩
  change y = policy at hp
  subst y
  exact excluded E L H hy
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  exact atEveryLaw (fun f => f (fun _ => false)) (fun f => f 0)
    (fun f => ∀ n, f n = 0) rfl (fun _ => rfl) (h p)
end
end ObservedStock
#print axioms ObservedStock.legal
#print axioms ObservedStock.sameState
#print axioms ObservedStock.history
#print axioms ObservedStock.permitted
#print axioms ObservedStock.excluded
#print axioms ObservedStock.atEveryLaw
#print axioms ObservedStock.separation
