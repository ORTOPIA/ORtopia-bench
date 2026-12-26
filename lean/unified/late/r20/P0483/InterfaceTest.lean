import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem sameSiteOperation {p : Parameter} (d : Input p) (v : V p) (s : Stop p)
    (b : Finset (Person p)) (t : ℝ)
    (hd : d.travel v [s] 1 s.position s t = 0)
    (hs : d.service v [s] 1 s t = 1) :
    price d v [s] t 1 s.position b [s] 0 =
      (b.card:ℝ)+1+(if s.pickup then d.alpha else 0) := by
  simp [price, timing, hd, hs]
#print axioms sameSiteOperation
end
