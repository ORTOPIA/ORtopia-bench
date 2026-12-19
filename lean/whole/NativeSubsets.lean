import Mathlib.Data.Finset.Card

namespace NativeSubsets
/-- Starting at every customer pair and inserting any missing customer enumerates all required cuts. -/
theorem coverCustomerSubsets {α : Type} [DecidableEq α] (client : α → Prop) (listed : Finset α → Prop)
    (pairs : ∀ i j, client i → client j → i ≠ j → listed {i,j})
    (extend : ∀ s i, listed s → client i → i ∉ s → listed (insert i s))
    (s : Finset α) (hc : ∀ i ∈ s, client i) (size : 2 ≤ s.card) : listed s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at size
  | @insert a s ha ih =>
    by_cases eq : (insert a s).card = 2
    · obtain ⟨i,j,ne,h⟩ := Finset.card_eq_two.mp eq
      rw [h] at hc ⊢
      exact pairs i j (hc i (by simp)) (hc j (by simp)) ne
    · have large : 2 ≤ s.card := by rw [Finset.card_insert_of_not_mem ha] at size eq; omega
      exact extend _ _ (ih (fun i hi=>hc i (Finset.mem_insert_of_mem hi)) large) (hc a (by simp)) ha

end NativeSubsets
