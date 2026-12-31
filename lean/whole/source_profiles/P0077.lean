namespace CoverageProfile
open WholeReference PlanGraph PathShares
noncomputable section
set_option autoImplicit false
variable {p : Parameter}

def covered (p : Parameter) := ∀ (_ : H p) (k : K p), 0 < p.paths k

/-- Full determination on every parameter, including empty time and OD sets.
    C1 in the frozen AST quantifies only over pairs appearing in the path table. -/
theorem graph (d : Input p) (ok : (model p).accepts d) (y : Plan p) (v : Value p) :
    Reachable (model p) d y v ↔ covered p ∧ Reachable (submitted p) d y v := by
  constructor
  · intro h
    have keep := h
    obtain ⟨x,hx,_⟩ := h
    have cov : covered p := by
      intro m k
      exact Nat.pos_of_ne_zero (fun empty => impossible d m k empty x hx)
    exact ⟨cov,((pointwise cov).2 d ok y v).mp keep⟩
  · rintro ⟨cov,h⟩
    exact ((pointwise cov).2 d ok y v).mpr h

theorem criterion (d : Input p) (ok : (model p).accepts d) :
    (∀ y v, Reachable (model p) d y v ↔ Reachable (submitted p) d y v) ↔
    (covered p ∨ ¬ ∃ x, (submitted p).feasible d x) := by
  constructor
  · intro h
    by_cases c : covered p
    · exact Or.inl c
    right
    rintro ⟨x,hx⟩
    exact c ((graph d ok x _).mp ((h _ _).mpr ⟨x,hx,rfl,rfl⟩)).1
  · intro h y v
    rw [graph d ok]
    refine ⟨And.right,fun r => ⟨?_,r⟩⟩
    rcases h with c | no
    · exact c
    obtain ⟨x,hx,_⟩ := r
    exact False.elim (no ⟨x,hx⟩)

/-- Reading “nonempty” as an input requirement rejects a positive-demand
    instance explicitly accepted by the public input checker. -/
theorem uncovered : (model testP).accepts testD ∧ ¬ covered testP ∧
    ¬ (∀ y v, Reachable (model testP) testD y v ↔ Reachable (submitted testP) testD y v) := by
  have miss : ¬ covered testP := fun h => (lt_irrefl (0:Nat)) (h ⟨0,by decide⟩ ⟨0,by decide⟩)
  have ok : (model testP).accepts testD := zero_le_one
  exact ⟨ok,miss,fun h => ((criterion testD ok).mp h).elim miss
    (fun no => no ⟨testX,submittedPlan⟩)⟩
end
end CoverageProfile
#print axioms CoverageProfile.graph
#print axioms CoverageProfile.criterion
#print axioms CoverageProfile.uncovered
