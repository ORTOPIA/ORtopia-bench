import Source
open SourceKernel ModelJudge
set_option autoImplicit false
namespace Bound

/-- Interpret decisive rows concretely. All other definitions, private lifts,
    partial scalar conventions and feasibility conditions remain arbitrary.
    The residual contract may describe any model on the same public coordinates. -/
def restrict {I P V : Type} (m : Model I P V)
    (clauses : I → P → V → Prop) : Model I P V where
  Raw := m.Raw
  accepts := m.accepts
  feasible := fun d x => m.feasible d x ∧ clauses d (m.observe d x) (m.value d x)
  observe := m.observe
  value := m.value
  sense := indexedSheet.sense

/-- Specialize an original constraint at one valid business input. This
    weakens the row on all other inputs and retains all hidden witnesses. -/
def atInput {I P V : Type} (m : Model I P V) (d : I)
    (row : P → V → Prop) : Model I P V :=
  restrict m (fun i p v => i = d → row p v)

theorem rowHolds {I P V : Type} (m : Model I P V) (d : I) (row : P → V → Prop)
    (x : (atInput m d row).Raw d) (h : (atInput m d row).feasible d x) :
    row (m.observe d x) (m.value d x) := h.2 rfl

/-- Every complete model whose feasible lifts obey the specialized row
    survives adjoining that same row. No objective or raw witness is changed. -/
theorem covers {I P V : Type} {m : Model I P V} {d : I} {row : P → V → Prop}
    (sense : m.sense = indexedSheet.sense)
    (derivation : ∀ x : m.Raw d, m.feasible d x → row (m.observe d x) (m.value d x)) :
    atInput m d row = m := by
  have hf : (atInput m d row).feasible = m.feasible := by
    funext i x
    apply propext
    constructor
    · intro h
      exact h.1
    · intro hx
      refine ⟨hx, ?_⟩
      intro eq
      subst i
      exact derivation x hx
  change Model.mk m.Raw m.accepts (atInput m d row).feasible m.observe m.value indexedSheet.sense = m
  rw [hf, ← sense]

end Bound
