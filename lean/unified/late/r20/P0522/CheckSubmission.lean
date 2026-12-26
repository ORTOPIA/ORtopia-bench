import Submission
import Mathlib.Tactic.NormNum
open WholeReference
theorem sameBound (p : Parameter) (d : Input p) (x : Plan p) (r : ℝ) :
    (model p).value d (x,r) = (submitted p).value d (x,r) := rfl
theorem strictExtra {p} (d : Input p) (x : Plan p) (r : ℝ)
    (h : (model p).feasible d (x,r)) (c : p.Curve) :
    ∃ s : ℝ, (model p).feasible d (x,s) ∧ ¬ (submitted p).feasible d (x,s) := by
  let s := max r 2
  refine ⟨s, ⟨h.1,fun i => le_trans (h.2 i) (le_max_left _ _)⟩,?_⟩
  intro hx
  have hs : s ≤ 1 := (hx.2.2.2.2 c).2.1.2
  have hh : (2:ℝ) ≤ 1 := (le_max_right r 2).trans hs
  norm_num at hh
#print axioms sameBound
#print axioms strictExtra
