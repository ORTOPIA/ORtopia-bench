namespace QueuePaths
open WholeReference PlanGraph
noncomputable section
inductive Enforcement | everyPath | almostSure
def check (rule : Enforcement) (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  match rule with
  | .everyPath => model p
  | .almostSure => {model p with feasible := manuscript}
theorem aeGraph {p : Parameter} (d : Input p) (x : Plan p) (v : ℝ) :
    Reachable (check .almostSure p) d x v ↔ manuscript d x ∧ (submitted p).value d x = v := by
  constructor
  · rintro ⟨y,h,hp,hv⟩
    change y=x at hp
    subst y
    exact ⟨h,(bill d x).symm.trans hv⟩
  · rintro ⟨h,hv⟩
    exact ⟨x,h,rfl,(bill d x).trans hv⟩

theorem exactDifference {p : Parameter} (d : Input p) (law : Law d) (x : Plan p) (v : ℝ) :
    Reachable (check .everyPath p) d x v ↔
      Reachable (check .almostSure p) d x v ∧ ∀ w, Q d x w := by
  rw [aeGraph]
  change Reachable (model p) d x v ↔ _
  rw [graph d x law v]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩, fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
end
end QueuePaths
#print axioms QueuePaths.aeGraph
#print axioms QueuePaths.exactDifference
