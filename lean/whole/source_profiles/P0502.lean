namespace DispatchSwap
open WholeReference PlanGraph
noncomputable section
inductive Handover | retain | empty
def dispatch (rule : Handover) (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  match rule with
  | .retain => model p
  | .empty => refGraph p

def physical (rule : Handover) (p : Parameter) :=
  { dispatch rule p with accepts := fun d => (model p).accepts d ∧ Law d }

theorem emptyEquivalent (p : Parameter) : Equivalent (physical .empty p) (candGraph p) :=
  ⟨rfl,fun d h y v => full d h.1 h.2 y v⟩

theorem unchangedWhenIdle {p : Parameter} (d : Input p) (x : Plan p)
    (noSwap : ∀ i, column x i = 0) :
    (dispatch .empty p).value d x = (dispatch .retain p).value d x := by
  have same : emptyOnReplacement d x = d := by
    simp [emptyOnReplacement,noSwap]
  change (model p).value (emptyOnReplacement d x) x = (model p).value d x
  rw [same]
end
end DispatchSwap
#print axioms DispatchSwap.emptyEquivalent
#print axioms DispatchSwap.unchangedWhenIdle
