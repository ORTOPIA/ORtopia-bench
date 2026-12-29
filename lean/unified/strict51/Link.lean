import Bound
open SourceKernel ModelJudge
set_option autoImplicit false
namespace Manuscript

variable {I P V X D : Type}

/-- A block can use several equations, its private existential witnesses and
the objective simultaneously. Interpret it once for the same input and raw
witness. The other operators, domains, observations and values remain free.
This is the formal semantics of the documented block, not a parser for prose. -/
def interpret (k : Contract I X P V D) (block : I → P → V → Prop) :
    Contract I X P V D :=
  { k with rawDomain := fun i x =>
      k.rawDomain i x ∧ block i (k.observe i x) ((source k namedSheet).value i x) }

theorem join (k : Contract I X P V D) (block : I → P → V → Prop) :
    executable (interpret k block) indexedSheet =
    Bound.restrict (source k namedSheet) block := by
  rw [← checkedSlots, equivalentModel]
  have h : (source (interpret k block) namedSheet).feasible =
      (Bound.restrict (source k namedSheet) block).feasible := by
    funext i x
    apply propext
    constructor
    · exact fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c,d⟩,b⟩
    · exact fun ⟨⟨a,c,d⟩,b⟩ => ⟨⟨a,b⟩,c,d⟩
  change Model.mk _ _ (source (interpret k block) namedSheet).feasible _ _ _ = _
  rw [h]
  rfl

/-- The exact public graph of the original, unmodified sheet is preserved
whenever the typed interpretation is already satisfied by its raw lifts. -/
theorem conservative (k : Contract I X P V D) (block : I → P → V → Prop)
    (satisfies : ∀ i x, (source k namedSheet).feasible i x →
      block i (k.observe i x) ((source k namedSheet).value i x)) :
    executable (interpret k block) indexedSheet = source k namedSheet := by
  rw [join]
  have hf : (Bound.restrict (source k namedSheet) block).feasible =
      (source k namedSheet).feasible := by
    funext i x
    exact propext ⟨And.left, fun h => ⟨h, satisfies i x h⟩⟩
  change Model.mk _ _ (Bound.restrict (source k namedSheet) block).feasible _ _ _ = _
  rw [hf]
  rfl

/-- Quantify over all remaining private types, operators, and projections. -/
def Separated (ref : Model I P V) (block : I → P → V → Prop) : Prop :=
  ∀ {X D : Type} (k : Contract I X P V D),
    ¬ PlanGraph.Strict.AllFeasible ref (executable (interpret k block) indexedSheet)

theorem lift (ref : Model I P V) (block : I → P → V → Prop)
    (h : ∀ m : Model I P V, ¬ PlanGraph.Strict.AllFeasible ref (Bound.restrict m block)) :
    Separated ref block := by
  intro X D k
  rw [join]
  exact h (source k namedSheet)

theorem original {ref : Model I P V} {block : I → P → V → Prop}
    (h : Separated ref block) (k : Contract I X P V D)
    (satisfies : ∀ i x, (source k namedSheet).feasible i x →
      block i (k.observe i x) ((source k namedSheet).value i x)) :
    ¬ PlanGraph.Strict.AllFeasible ref (source k namedSheet) := by
  rw [← conservative k block satisfies]
  exact h k

end Manuscript
#print axioms Manuscript.join
#print axioms Manuscript.conservative
#print axioms Manuscript.lift
#print axioms Manuscript.original
