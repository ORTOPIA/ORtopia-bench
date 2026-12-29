import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
open WholeReference
noncomputable section
-- The formal reference assumes no equations for the limsup operator.
-- On this reference input it is constant 1, which is not the ordinary limsup.
private def idx519 : Parameter := ⟨Unit⟩
private def pref519 : Nat → (Nat → ℝ) → ℝ
| 0, _ => 0
| n+1, f => pref519 n f + f n
private def data519 : Input idx519 where
 lead := 1
 holding := 1
 penalty := 1
 meanDemand := 0
 demand := fun _ _ => 0
 stock := fun _ _ _ => 0
 arrival := fun _ _ _ => 0
 conditional := fun _ _ _ _ => 0
 prefixSum := pref519
 limsup := fun _ => 1
 almostSure := fun P => ∀ u, P u
 expect := fun X => X ()
private def plan519 : Plan idx519 := ⟨0⟩
theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
 intro H
 have acc : (model idx519).accepts data519 := by
  exact ⟨by decide, by change (1:ℝ) > 0; norm_num, by change (1:ℝ) > 0; norm_num, le_rfl, fun _ => rfl, fun _ => ⟨rfl,fun _ => rfl⟩⟩
 have feas : (model idx519).feasible data519 plan519 := by
  refine ⟨le_rfl, ?_⟩
  change ∀ _ : idx519.Omega, _
  intro u
  refine ⟨rfl, fun t => ⟨fun _ => rfl, le_rfl, le_rfl, ?_, ?_⟩⟩
  · change (0:ℝ) = max (0 - 0) 0 + 0
    norm_num
  · change (0:ℝ) = max (0 - 0) 0
    norm_num
 refine PlanGraph.refOnly (a:=model idx519) (b:=submitted idx519) data519 plan519 acc feas ?_ (H idx519)
 rintro ⟨x,_,hp,hv⟩
 change x.1 = plan519 at hp
 change 1 * x.1.target - 1 * (0:ℝ) + (1+1) * 1 = 1 at hv
 rw [hp] at hv
 norm_num [plan519] at hv
end
#print axioms verified
