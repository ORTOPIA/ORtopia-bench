import Submission
import PlanGraph
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.NormNum

namespace OffAxis
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

open MeasureTheory Set
/- Reference plans are unrestricted before time zero. A constant positive
   cumulative control on the full real line has no submitted lift, because
   the latter requires the negative-time extension to vanish. -/
abbrev p : Parameter := ⟨1,Unit,Unit,ENNReal⟩
def d : Input p where
  discount := 1
  holding := fun _ => 1
  matrix := fun _ _ => 1
  brownian := fun _ _ _ _ => 0
  almostSure := fun _ f => f ()
  adapted := fun _ f => ∀ w v t, f w t = f v t
  cadlag := fun f => Continuous f
  expect := fun _ f => f ()
  integral := fun f => ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (f t)
def x : Plan p := ⟨(),fun _ _ _ => 1⟩
theorem legal : (model p).accepts d := by
  refine ⟨⟨Nat.zero_lt_one,zero_lt_one⟩,?_,?_,?_⟩
  · intro i
    norm_num [d,p,Fin.sum_univ_one]
  · intro i j
    exact ⟨fun ne => (ne (Subsingleton.elim _ _)).elim,fun k _ => Subsingleton.elim _ _⟩
  · exact fun _ _ => ⟨fun _ _ _ => rfl,rfl⟩
theorem good : (model p).feasible d x := by
  refine ⟨fun _ => ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,?_,?_⟩
  · intro i w
    refine ⟨continuous_const,?_⟩
    simp only [d,p,x,Fin.sum_univ_one]
    exact continuous_const
  · intro i
    refine ⟨zero_le_one, fun _ _ => ⟨?_,fun _ _ => le_rfl⟩⟩
    norm_num [d,p,x,Fin.sum_univ_one]
theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y)
    (he : (submitted p).observe d y = x) : False := by
  have ht : y.1.control 0 () (-1) = 0 := h.2.1.1 0 () (-1) (Or.inl (by norm_num))
  change y.1 = x at he
  rw [he] at ht
  exact one_ne_zero ht
end
end OffAxis

open OffAxis
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  exact bad y hy he
#print axioms verified
