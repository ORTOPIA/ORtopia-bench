namespace TerminalProfile
open WholeReference PlanGraph HubTrips
open scoped BigOperators
noncomputable section
set_option autoImplicit false
variable {p : Parameter}

theorem cancel {ι : Type} [Fintype ι] (f : ι → ι → ℝ) :
    (∑ i, ∑ j, (f i j - f j i)) = 0 := by
  simp only [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Finset.sum_comm)

theorem netZero (d : Input p) (x : Plan p) (r : Trip p) :
    (∑ i, balance d x r i) = 0 := by
  unfold balance
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [cancel (fun i j => bit (x.hubUsed r i j)),
      cancel (fun i j => bit (x.arcUsed r i j)), add_zero]

theorem distinct (d : Input p) (x : Plan p) (h : (model p).feasible d x) :
    ∀ r, d.origin r ≠ d.dest r := by
  intro r eq
  have cert (i : N p) : balance d x r i = if i = d.origin r then 1 else 0 := by
    have e := h.2.2.2.2.2.1 r i
    rw [←eq] at e
    by_cases hit : i = d.origin r <;> simpa only [balance,if_pos,if_neg,hit] using e
  have bad := netZero d x r
  simp [cert] at bad

/-- Exact relation on the unrestricted public input carrier. The first-match
    convention adds a unit of total supply when the endpoints coincide. -/
theorem graph (d : Input p) (ok : (model p).accepts d) (x : Plan p) (v : Value p) :
    Reachable (model p) d x v ↔
    (∀ r, d.origin r ≠ d.dest r) ∧ Reachable (submitted p) d x v := by
  constructor
  · intro h
    have c : ∀ r, d.origin r ≠ d.dest r := by
      obtain ⟨y,hy,_⟩ := h
      exact distinct d y hy
    exact ⟨c,(pointwise d ok c x v).mp h⟩
  · rintro ⟨c,h⟩
    exact (pointwise d ok c x v).mpr h

theorem criterion (d : Input p) (ok : (model p).accepts d) :
    (∀ x v, Reachable (model p) d x v ↔ Reachable (submitted p) d x v) ↔
    ((∀ r, d.origin r ≠ d.dest r) ∨ ¬ ∃ x, (submitted p).feasible d x) := by
  constructor
  · intro h
    by_cases c : ∀ r, d.origin r ≠ d.dest r
    · exact Or.inl c
    right
    rintro ⟨x,hx⟩
    exact c ((graph d ok x _).mp ((h _ _).mpr ⟨x,hx,rfl,rfl⟩)).1
  · intro h x v
    rw [graph d ok]
    refine ⟨And.right,fun r => ⟨?_,r⟩⟩
    rcases h with c | no
    · exact c
    obtain ⟨y,hy,_⟩ := r
    exact False.elim (no ⟨y,hy⟩)
end
end TerminalProfile
#print axioms TerminalProfile.netZero
#print axioms TerminalProfile.distinct
#print axioms TerminalProfile.graph
#print axioms TerminalProfile.criterion
