import Reformulation

namespace NativeTransfer
open ModelJudge

/-- Whole-model equivalence on a common observable plan. Feasibility and
objective comparisons may use legality of the input. Raw feasibility outside
that domain is deliberately irrelevant to attainment. -/
theorem ofPlanPredicates {I P V : Type}
    (a b : Model I P V)
    (forwardMap : (i : I) → a.Raw i → b.Raw i)
    (backwardMap : (i : I) → b.Raw i → a.Raw i)
    (hs : a.sense = b.sense) (hd : ∀ i, a.accepts i ↔ b.accepts i)
    (hf : ∀ i, a.accepts i → ∀ x, a.feasible i x →
      b.feasible i (forwardMap i x) ∧ b.observe i (forwardMap i x) = a.observe i x ∧
      b.value i (forwardMap i x) = a.value i x)
    (hb : ∀ i, b.accepts i → ∀ x, b.feasible i x →
      a.feasible i (backwardMap i x) ∧ a.observe i (backwardMap i x) = b.observe i x ∧
      a.value i (backwardMap i x) = b.value i x) :
    Equivalent a b := by
  apply Reformulation.Obligations.equivalent
  exact ⟨hs, hd, fun i hi x hx => ⟨_, hf i hi x hx⟩,
    fun i hi x hx => ⟨_, hb i hi x hx⟩⟩

theorem differentDomainsAt {I P V : Type} (a b : Model I P V) (i : I)
    (h : ¬ (a.accepts i ↔ b.accepts i)) : ¬ Equivalent a b :=
  fun eqv => h (eqv.2.1 i)


/-- Replace a scalar objective expression by a private decision equal to it. -/
def objectiveGraph {I P V : Type} (m : Model I P V) : Model I P V where
  Raw := fun i => m.Raw i × V
  accepts := m.accepts
  feasible := fun i y => m.feasible i y.1 ∧ y.2 = m.value i y.1
  observe := fun i y => m.observe i y.1
  value := fun _ y => y.2
  sense := m.sense

theorem objectiveGraph_iff {I P V : Type} (a b : Model I P V) :
    Equivalent a (objectiveGraph b) ↔ Equivalent a b := by
  have transfer : Equivalent b (objectiveGraph b) := by
    apply ofPlanPredicates b (objectiveGraph b) (fun i x => (x,b.value i x)) (fun _ y => y.1) rfl (fun _ => Iff.rfl)
    · intro _ _ x hx; exact ⟨⟨hx,rfl⟩,rfl,rfl⟩
    · intro _ _ y hy; exact ⟨hy.1,rfl,hy.2.symm⟩
  constructor
  · rintro ⟨hs,hd,ho⟩
    exact ⟨hs,hd,fun i p v => (ho i p v).trans (transfer.2.2 i p v).symm⟩
  · rintro ⟨hs,hd,ho⟩
    exact ⟨hs,hd,fun i p v => (ho i p v).trans (transfer.2.2 i p v)⟩

end NativeTransfer
