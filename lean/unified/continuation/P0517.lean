import Submission
import PlanGraph
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.NormNum

namespace FiniteSeason
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

open MeasureTheory Set
/- The reference checks only the first period. The submitted plan requires
   every natural-number index, even after the last season, to quote the rule.
   This detects a difference in the public trajectory extension only. -/
abbrev p : Parameter := ⟨1,1,Unit,ℝ⟩
def d : Input p where
  capacity := 1
  low := 1
  high := 2
  intercept := 0
  slope := -2
  lowIntercept := -1
  highIntercept := 1
  lowSlope := -3
  highSlope := -1
  link := fun _ => 1/2
  uniformDraw := fun w _ => w
  history := fun _ _ _ => ()
  expect := fun f => ∫ w in Icc (0:ℝ) 1, f w
  almostSure := fun A => ∀ᵐ w ∂volume.restrict (Icc (0:ℝ) 1), A w
def x : Plan p where
  rule := fun _ => 1
  quoted := fun _ n => if n = 0 then 1 else 0
  sold := fun w _ => w < (1:ℝ)/2
  stock := fun _ _ => 1

theorem legal : (model p).accepts d := by norm_num [model,p,d]
theorem good : (model p).feasible d x := by
  refine ⟨fun _ => ⟨le_rfl,by norm_num [x,d]⟩,?_,?_⟩
  · intro w n h
    change n < 1 * 1 at h
    have hn : n = 0 := by omega
    subst n
    rfl
  · apply Filter.eventually_of_forall
    intro w s
    refine ⟨rfl,?_⟩
    intro t
    exact ⟨⟨fun h => ⟨Nat.zero_lt_one,h⟩,fun h => h.2⟩,
      fun h => False.elim (Nat.not_lt_of_ge (Nat.succ_pos t.val) h)⟩
theorem bad : ¬ (submitted p).feasible d x := by
  intro h
  have v : (0 : ℝ) = 1 := (h.2.1 0 1).1
  exact zero_ne_one v
end
end FiniteSeason

open FiniteSeason
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  change y = x at he
  subst y
  exact bad hy
#print axioms verified
