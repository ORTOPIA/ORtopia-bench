import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem dayZero {p : Parameter} (d : Input p) (x : Plan p) (i : Node p)
    (h : d.observed i ≤ 0) : overflow d x i 0 = 1 := by simp [overflow,h]
theorem twoDumpCopies {p : Parameter} (d : Input p) (a b : Edge p)
    (hi : a.2.2 ∈ d.dumps) (hd : Disjoint d.bins d.dumps)
    (ho : Disjoint d.depots d.dumps) : ¬follows d a b := by
  rintro ⟨_,h | h⟩
  · exact Finset.disjoint_left.mp hd h.1 hi
  · exact Finset.disjoint_left.mp ho h.1 hi
theorem nonBinary {p : Parameter} (d : Input p) (x : Plan p) (i : Node p) (t : Day p)
    (hz : x.target i t = some (1/3)) : level x i t = 1/3 := by simp [level,hz]
theorem dependentHit {p : Parameter} (d : Input p) (i : Node p) (a : ℝ) :
    hit d i 0 1 a =
      (d.joint ({ξ | total d i 0 1 ξ < a} ∩ {ξ | a ≤ total d i 0 2 ξ})).toReal /
        (d.joint {ξ | total d i 0 1 ξ < a}).toReal := by simp [hit]
#print axioms dependentHit
#print axioms twoDumpCopies
end
