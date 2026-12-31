namespace FiniteQuotes
open ArrivalLearning ModelJudge
noncomputable section
def nonnegativeQuotes (p : Parameter) : Model (Input p) (PublishedPolicy p) EReal :=
  { model p with feasible := fun d r => admissible d r ∧ ∀ i b, 0 ≤ (model p).observe d r i b }

theorem graph (p : Parameter) (d : Input p) (x : PublishedPolicy p) (v : EReal) :
    (∃ r, (nonnegativeQuotes p).feasible d r ∧ (nonnegativeQuotes p).observe d r = x ∧
       (nonnegativeQuotes p).value d r = v) ↔
    (∃ r, (model p).feasible d r ∧ (model p).observe d r = x ∧ (model p).value d r = v) ∧
       ∀ i b, 0 ≤ x i b := by
  constructor
  · rintro ⟨r,⟨hr,h⟩,rfl,hv⟩
    exact ⟨⟨r,hr,rfl,hv⟩,h⟩
  · rintro ⟨⟨r,hr,rfl,hv⟩,h⟩
    exact ⟨r,⟨hr,h⟩,rfl,hv⟩
theorem different : ¬ Equivalent (WholeReference.model one) (nonnegativeQuotes one) :=
  strictGap _ (fun _ _ hx => hx.2)

theorem dominated {p : Parameter} {d : Input p} {r : Realization p}
    (hr : admissible d r) (hidden : ℝ) (s : State) (marks : List (ℝ × ℝ))
    (hw : ∀ m ∈ marks, 0 ≤ m.2) :
    (nonnegativeQuotes p).feasible d (clip r) ∧
    (marks.foldl (afterArrival d r hidden) s).lastReceipt ≤
      (marks.foldl (afterArrival d (clip r) hidden) (keep s)).lastReceipt := by
  rw [clipHistory d r hidden s marks hw]
  exact ⟨⟨clipAdmissible hr,fun _ _ => le_max_right _ _⟩,le_max_left _ _⟩
end
end FiniteQuotes
#print axioms FiniteQuotes.graph
#print axioms FiniteQuotes.different
#print axioms FiniteQuotes.dominated
