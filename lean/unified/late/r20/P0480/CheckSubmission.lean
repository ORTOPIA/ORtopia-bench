import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem insideEnvelope {p : Parameter} (d : Input p) (x : Plan p) (t : Step p)
    (i : Coord p) (a b lo hi : ℝ)
    (h : checkBox d x t i lo hi) (ha : lo ≤ a) (hb : b ≤ hi)
    (hs : a ≤ x.state t i) (hs' : x.state t i ≤ b) :
    checkBox d x t i a b :=
  ⟨le_trans h.1 ha,le_trans hb h.2.1,hs,hs'⟩
theorem onlineObjective {p : Parameter} (d : Input p) (x : Plan p) :
    (submitted p).value d x = (model p).value d x := rfl
#print axioms insideEnvelope
end
