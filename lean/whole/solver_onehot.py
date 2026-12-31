"""Replace product rows for one-hot decisions by conditional pointwise bounds."""

IMPORTS = ("Mathlib.Algebra.Order.BigOperators.Group.Finset", "Mathlib.Data.Real.Basic",
           "Mathlib.Algebra.BigOperators.Fin")


def applicable(reference, compiled):
    a = reference.partition("feasible :=")[2].partition("observe :=")[0]
    b = compiled.get("feasible", "")
    return ("∑" in a and "∑" in b and "∨" in a and "¬" in b and "→" in b
            and " * " in a and "≤" in a and "≤" in b)


def source(reference, compiled):
    return """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

private theorem zeroOrAvailable {x : ℝ} {a : Prop} :
    (x = 0 ∨ a ∧ x = 1) ↔ ((x = 0 ∨ x = 1) ∧ (¬a → x = 0)) := by
  constructor
  · rintro (h | ⟨ha, h⟩)
    · exact ⟨.inl h, fun _ => h⟩
    · exact ⟨.inr h, fun hn => absurd ha hn⟩
  · rintro ⟨hx, h⟩
    by_cases ha : a
    · exact hx.imp_right (fun e => ⟨ha,e⟩)
    · exact .inl (h ha)

private theorem oneHotBounds {n : ℕ} {f g : Fin n → ℝ} {a : Fin n → Prop} {z : ℝ}
    (hz : z = 0 ∨ z = 1)
    (hf : ∀ i, f i = 0 ∨ a i ∧ f i = 1)
    (hg : ∀ i, a i → g i = 0 ∨ g i = 1)
    (ht : (∑ i, f i) = 1) :
    (∑ i, g i * f i) ≤ z ↔ ∀ i, a i → g i = 1 → f i ≤ z := by
  have nonneg : 0 ≤ z := by rcases hz with h | h <;> simp [h]
  constructor
  · intro h i _ hi
    have positive : ∀ j, 0 ≤ g j * f j := by
      intro j
      rcases hf j with h0 | ⟨ha, h1⟩
      · simp [h0]
      · rcases hg j ha with h0 | h0 <;> simp [h0,h1]
    have lower := Finset.single_le_sum (f := fun j => g j * f j)
        (fun j _ => positive j) (Finset.mem_univ i)
    simpa only [hi,one_mul] using lower.trans h
  · intro h
    calc
      _ ≤ ∑ i, z * f i := by
        apply Finset.sum_le_sum
        intro i _
        rcases hf i with h0 | ⟨ha, h1⟩
        · simp [h0]
        · rcases hg i ha with hg0 | hg1
          · simpa [hg0,h1] using nonneg
          · simpa [hg1,h1] using h i ha hg1
      _ = z := by rw [← Finset.mul_sum, ht, mul_one]

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 450000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · simp only [gold, submitted, WholeReference.model] at hd hx ⊢
        repeat' (replace hd := hd.2)
        first
        | obtain ⟨cap, allowed, total, rows⟩ := hx
          refine ⟨cap, fun u i => (zeroOrAvailable.mp (allowed u i)).1,
            fun u i => (zeroOrAvailable.mp (allowed u i)).2, total, ?_⟩
          intro r j u i h
          exact (oneHotBounds (cap r j) (allowed u)
            (fun k a => hd u k r ⟨a,h.1⟩ j) (total u)).mp
              (rows u r h.1 j) i h.2.1 h.2.2
        | obtain ⟨cap, binary, guard, total, rows⟩ := hx
          refine ⟨cap, fun u i => zeroOrAvailable.mpr ⟨binary u i,guard u i⟩, total, ?_⟩
          intro u r h j
          apply (oneHotBounds (cap r j)
            (fun i => zeroOrAvailable.mpr ⟨binary u i,guard u i⟩)
            (fun k a => hd u k r ⟨a,h⟩ j) (total u)).mpr
          exact fun i a e => rows r j u i ⟨h,a,e⟩
      · simp only [gold, submitted, WholeReference.model, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc]
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
