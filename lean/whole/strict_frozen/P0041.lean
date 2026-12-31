import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option maxRecDepth 5600
set_option maxHeartbeats 5500000

namespace RigDelivery
/- A truck serves the sole customer with the drone staying on board.
   The frozen plan also reports service by the drone, although the
   private flag is false. The two flags are separate in submitted. -/
abbrev q : Parameter := ⟨1,1⟩
def datum : Input q :=
  ⟨fun _ => true,fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,
   fun _ => 0,fun _ => 0,1,1,1,1,1,1,1,0,10,1,1,1⟩
def go (i j : N q) : Bool :=
  decide ((i = .inl false ∧ j = .inr 0) ∨ (i = .inr 0 ∧ j = .inl true))
def plan : Plan q :=
  ⟨fun _ => go,fun _ _ _ => false,fun _ _ _ => false,fun _ _ => true,
   fun _ _ => true,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
   fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ => 0,fun _ _ => false,
   fun _ _ => 0,fun _ _ => 0,fun _ _ => 1,fun _ _ => 0,fun _ _ => 1⟩
def raw : (submitted q).Raw datum := ⟨plan,fun _ => false⟩
theorem legal : (model q).accepts datum := by norm_num [model,datum]
theorem feasible : (submitted q).feasible datum raw := by
  dsimp only [submitted,raw,plan,datum,q]
  refine ⟨?_,?_,?_,⟨0,⟨.inl false,.inl true,?_,?_⟩,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [go,q,N,I,K,Sum.forall,Bool.forall_bool,Fintype.sum_sum_type,
    Fintype.sum_bool,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.ext_iff]
theorem separate : ¬ ∀ p : Parameter, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model q) (b:=submitted q) datum raw legal feasible ?_ (h q)
  rintro ⟨x,hx,hp,_⟩
  change x = plan at hp
  have e := (hx.2.2.2.2.1 0).1
  rw [hp] at e
  change (∑ _ : Fin 1, ((1:ℝ)+1)) = 1 at e
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero] at e
end RigDelivery
end
#print axioms RigDelivery.legal
#print axioms RigDelivery.feasible
#print axioms RigDelivery.separate
