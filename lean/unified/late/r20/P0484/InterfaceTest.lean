import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem oldPickupPremium (n : Nat) (s t u : ℝ) :
    initialCost true n s t u = initialCost false n s t u + (u-s) := by simp [initialCost]
theorem singlePickup {p : Parameter} (d : Input p) (h : H p) (v : V p) (z : Anchor p)
    (x : Point) (l : Person p) (ht : d.travel h v z 1 x (d.location h l true) = 0)
    (hs : d.service h v z 1 (l,true) = 1) :
    charge d h v z 1 x ∅ 0 [(l,true)] = 1 := by simp [charge, ht, hs]
#print axioms singlePickup
end
