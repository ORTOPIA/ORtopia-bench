import ModelJudge

/-! Whole-model proof obligations for a shared business input, plan and objective
type. Each side keeps its own type of raw decisions. Parameter and field adapters
must already be fixed when the two models are supplied. -/
namespace Reformulation

open ModelJudge
set_option autoImplicit false

variable {I P V : Type} {standard candidate : Model I P V}

/-- A goal for a concrete pair of models. Its four fields require proofs. -/
structure Obligations (standard candidate : Model I P V) : Prop where
  sense : standard.sense = candidate.sense
  domains : ∀ i, standard.accepts i ↔ candidate.accepts i
  forward : Transfers standard candidate
  backward : Transfers candidate standard

/-- Build one direction from an explicit transformation of any legal feasible
solution. It may use the feasibility hypotheses to construct auxiliaries. -/
theorem transferOfMap
    (transform : (i : I) → standard.accepts i →
      (x : standard.Raw i) → standard.feasible i x → candidate.Raw i)
    (preserves : ∀ i hi x hx,
      let y := transform i hi x hx
      candidate.feasible i y ∧ candidate.observe i y = standard.observe i x ∧
        candidate.value i y = standard.value i x) :
    Transfers standard candidate :=
  fun i hi x hx => ⟨transform i hi x hx, preserves i hi x hx⟩

/-- The certificate is sufficient for the benchmark's existing whole-model verdict. -/
theorem Obligations.equivalent (h : Obligations standard candidate) :
    Equivalent standard candidate :=
  equivalentOfTransfers h.sense h.domains h.forward h.backward

private theorem transfersOfAttainments {a b : Model I P V}
    (preserves : ∀ i p v, Attains a i p v → Attains b i p v) :
    Transfers a b := by
  intro i hi x hx
  obtain ⟨_, y, hy, hp, hv⟩ := preserves i _ _ (attainsOfFeasible a i x hi hx)
  exact ⟨y, hy, hp, hv⟩

/-- Every equivalent pair admits these two existential transfer proofs, even
when the two raw decision representations are not in bijection. -/
theorem obligations_iff_equivalent :
    Obligations standard candidate ↔ Equivalent standard candidate := by
  refine ⟨Obligations.equivalent, ?_⟩
  rintro ⟨hs, hd, outcomes⟩
  exact ⟨hs, hd,
    transfersOfAttainments (fun i p v => (outcomes i p v).mp),
    transfersOfAttainments (fun i p v => (outcomes i p v).mpr)⟩

end Reformulation
