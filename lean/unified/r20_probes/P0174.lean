import CheckSubmission

namespace R20Probe
open WholeReference Routes
variable {p : Parameter}
-- Only the rank of the artificial end node and the time at the artificial
-- origin can change. All orders along the paths, including all arc choices,
-- are observed. The times at shelves and the terminal remain observed too.
def samePath {n} (r s : Path n) : Prop :=
  r.arc = s.arc ∧ ∀ j, j ≠ last n → r.order j = s.order j
def sameOperations (x y : Plan p) : Prop :=
  x.assignment = y.assignment ∧ x.robotVisits = y.robotVisits ∧
  x.pickerVisits = y.pickerVisits ∧ x.quantity = y.quantity ∧ x.item = y.item ∧
  (∀ r, samePath (x.robotPath r) (y.robotPath r)) ∧
  (∀ a, samePath (x.pickerPath a) (y.pickerPath a)) ∧
  (∀ s, samePath (x.queue s) (y.queue s)) ∧
  (∀ r j, j ≠ first p.shelves → x.robotArrival r j = y.robotArrival r j) ∧
  (∀ a j, j ≠ first p.shelves → x.pickerArrival a j = y.pickerArrival a j) ∧
  x.pickStart = y.pickStart

theorem checked (p : Parameter) :
    (model p).sense = (submitted p).sense ∧ ∀ d, (model p).accepts d →
      (∀ y, (model p).feasible d y →
        ∃ z, (submitted p).feasible d z ∧
          sameOperations ((model p).observe d y) ((submitted p).observe d z) ∧
          (model p).value d y = (submitted p).value d z) ∧
      (∀ z, (submitted p).feasible d z →
        ∃ y, (model p).feasible d y ∧ (model p).observe d y = (submitted p).observe d z ∧
          (model p).value d y = (submitted p).value d z) := by
  refine ⟨rfl,fun d hd => ⟨?_,?_⟩⟩
  · intro y hy
    obtain ⟨hf,he⟩ := R20.toArc hd.2.1 hd.2.2.1 hy
    refine ⟨repack y.1, hf, ?_, he.symm⟩
    change sameOperations y.1 (repack y.1)
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,rfl⟩
    · exact fun _ => ⟨rfl, fun _ hj => (if_neg hj).symm⟩
    · exact fun _ => ⟨rfl, fun _ hj => (if_neg hj).symm⟩
    · exact fun _ => ⟨rfl, fun _ hj => (if_neg hj).symm⟩
    · exact fun _ _ hj => (if_neg hj).symm
    · exact fun _ _ hj => (if_neg hj).symm
  · intro z hz
    exact ⟨(z, (submitted p).value d z), R20.fromArc hd hz, rfl, rfl⟩
#print axioms checked
end R20Probe
