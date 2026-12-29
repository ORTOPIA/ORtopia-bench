import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Dirac

open WholeReference MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace ServiceExtension

-- Reference checks the service trajectory only for t ≥ 0; the public
-- submitted plan uses a prescribed zero extension to negative times.
abbrev index : Parameter := ⟨1,1,Unit,⊤⟩
def input : Input index where
  scale := 1
  discount := 1
  holding := fun _ => 1
  needs := fun _ _ => True
  heavy := fun _ => True
  initial := fun _ _ => 0
  arrivals := fun _ _ _ => 0
  completions := fun _ _ _ => 0
  renewalTime := fun _ _ n => n
  measurable := fun _ => True
  continuousPath := fun _ => True
  increasesAt := fun _ _ => True
  law := @Measure.dirac Unit ⊤ ()
def plan : Plan index := ⟨fun _ _ t => if t < 0 then 1 else 0⟩

theorem accepted : (model index).accepts input := by
  refine ⟨?_,⟨by decide,by exact zero_lt_one,by decide,0,trivial⟩,
    fun _ => ⟨zero_lt_one,⟨0,trivial⟩,fun _ => ⟨le_rfl,rfl,rfl⟩⟩,
    fun _ => ⟨0,trivial⟩,?_,fun _ _ _ => .inl (fun _ _ => trivial)⟩
  · letI : MeasurableSpace Unit := ⊤
    change IsProbabilityMeasure (Measure.dirac ())
    infer_instance
  · intro i j hij
    exact (hij (Subsingleton.elim (α:=Fin 1) i j)).elim

theorem referenceOK : (model index).feasible input plan := by
  have zero (i : Fin index.nJob) (w : index.Omega) (t : ℝ) (ht : 0 ≤ t) :
      plan.service i w t = 0 := if_neg (not_lt_of_ge ht)
  refine ⟨fun _ _ _ => trivial,?_,?_,?_,?_⟩
  · intro w i
    refine ⟨zero _ _ 0 le_rfl,trivial,?_⟩
    rintro s t ⟨hs,hst⟩
    rw [zero i w s hs,zero i w t (hs.trans hst)]
  · intro w i
    refine ⟨?_,trivial,?_⟩
    · simp only [zero _ w 0 le_rfl, ite_self, Finset.sum_const_zero, sub_zero]
    · rintro s t ⟨hs,hst⟩
      simpa only [zero _ w s hs,zero _ w t (hs.trans hst),ite_self,Finset.sum_const_zero,sub_zero] using hst
  · intro w t ht j
    rw [zero j w t ht]
    norm_num [input]
  · intro w t ht i _
    norm_num [input]

theorem rejected : ¬ (submitted index).feasible input plan := by
  intro a
  have h := (a.2.1 0 ()).2.2.1 (-1)
  have bad := h.1 (by norm_num)
  norm_num [plan] at bad
end ServiceExtension

open ServiceExtension

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  obtain ⟨x,ok,eq,_⟩ := ((h index).2 input accepted plan _).mp ⟨plan,referenceOK,rfl,rfl⟩
  change x = plan at eq
  subst x
  exact rejected ok
#print axioms verified
end
