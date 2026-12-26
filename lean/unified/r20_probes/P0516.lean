import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace R20Probe
open MeasureTheory WholeReference
noncomputable section

-- A zero-probability shock is still an element of Omega. A policy almost
-- surely preserving one unit of stock need not do so at that shock too.
def p : Parameter := ⟨1, Unit, Bool, ⊤⟩
def d : Input p where
  low := 0
  high := 1
  initial := 1
  penalty := 1
  holding := 1
  curve := fun _ => 1
  shock := fun w _ => if (show Bool from w) then 1 else 0
  firstInfo := ()
  advance := fun _ _ _ _ => ()
  inventory := fun _ _ _ _ => 1
  history := fun _ _ _ _ => ()
  law := Measure.dirac false

def x : Plan p := ⟨fun _ => 0, fun _ => 2⟩

theorem checked :
    (model p).accepts d ∧
    (∃ y, (model p).feasible d y) ∧
    ¬ (∃ y, (submitted p).feasible d y) := by
  haveI : MeasurableSingletonClass p.Omega := ⟨fun _ => trivial⟩
  refine ⟨⟨?_, by decide, by norm_num [d], by norm_num [d]⟩, ⟨x, ?_, ?_⟩, ?_⟩
  · change IsProbabilityMeasure (Measure.dirac (false : p.Omega))
    infer_instance
  · unfold SignedIntegral.pos
    rw [show d.law = Measure.dirac (false : p.Omega) from rfl, lintegral_dirac]
    exact ENNReal.ofReal_ne_top
  · rw [Input.almostSure]
    apply (ae_dirac_iff (by trivial)).mpr
    norm_num [d, x, p, Fin.forall_fin_succ]
  · rintro ⟨y, hy⟩
    have h0 : (1:ℝ) = max (y.target () - (1+0)) 0 := (hy.2.2.2.2.1 false ⟨0, by decide⟩).1
    have h1 : (1:ℝ) = max (y.target () - (1+1)) 0 := (hy.2.2.2.2.1 true ⟨0, by decide⟩).1
    rcases max_choice (y.target () - (1+0)) 0 with h | h <;>
      rcases max_choice (y.target () - (1+1)) 0 with k | k <;> linarith
#print axioms checked
end
end R20Probe
