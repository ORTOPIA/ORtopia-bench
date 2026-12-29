import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DefectP0015
abbrev par : Parameter := ⟨1,1,1⟩
def d (b : Bool) : Input par := ⟨fun _ _ => false, fun _ _ _ => b,
  fun _ _ _ => false, fun _ _ => false, fun _ => true, fun _ _ _ => false,
  1,fun _ => 1,fun _ => 0,0,fun _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0⟩
def x : Plan par := ⟨fun _ => true,fun _ _ _ => false,fun _ _ _ => false,
  fun _ _ _ => false,fun _ _ _ => false⟩

theorem declaredEqual : ∀ s i r, (d true).relevant s i = true →
    (d true).belongs s i r = (d false).belongs s i r := by simp [d]

theorem accepted (b : Bool) : (model par).accepts (d b) := by
  refine ⟨fun _ => zero_le_one, ?_⟩
  change (∑ _ : Fin 1, (1 : ℝ)) = 1
  simp

theorem feasible : (model par).feasible (d true) x := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intros; simp [x]
  · intros; contradiction
  · change (∑ _ : Fin 1, (1 : ℝ)) ≤ (1 : Nat)
    simp
  · intro r _
    change (∑ _ : Fin 1, if ∃ _ : Fin 1, true = true then (1 : ℝ) else 0) = 1
    simp
  · intro s r h; contradiction
  · intro s r h
    change decide (∃ _ : Fin 1, false = true) = true at h
    simp at h
  · intro s r h
    change decide (∃ _ : Fin 1, false = true) = true at h
    simp at h
  · intro s i h; contradiction

theorem unreachable (q z) : ¬ PlanGraph.Reachable (model par) (d false) q z := by
  rintro ⟨y,hy,_,_⟩
  have h := hy.2.2.2.1 0 rfl
  simp [d] at h

theorem reachable : PlanGraph.Reachable (model par) (d true) x ((model par).value (d true) x) :=
  ⟨x, feasible, rfl, rfl⟩

theorem noEquivalentIf (m : ModelJudge.Model (Input par) (Plan par) (Value par))
    (same : ∀ q z, PlanGraph.Reachable m (d true) q z → PlanGraph.Reachable m (d false) q z) :
    ¬ PlanGraph.Equivalent (model par) m := by
  intro eq
  exact unreachable _ _ ((eq.2 _ (accepted false) _ _).mpr
    (same _ _ ((eq.2 _ (accepted true) _ _).mp reachable)))

end DefectP0015
end
#print axioms DefectP0015.declaredEqual
#print axioms DefectP0015.accepted
#print axioms DefectP0015.feasible
#print axioms DefectP0015.unreachable
#print axioms DefectP0015.reachable
#print axioms DefectP0015.noEquivalentIf
