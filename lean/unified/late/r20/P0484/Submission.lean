import WholeReference
open WholeReference
noncomputable section
open scoped BigOperators
open Classical
def difference {p : Parameter} (d : Input p) (x : Decision p) (h : H p) :=
  cost d x h - match d.parent h with
  | none => baseline d
  | some a => cost d x a
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Decision p
  accepts := domain
  feasible := fun d x => (∀ h v, states d x h v) ∧
    ∀ h k, history d h = history d k →
      x.vehicle h=x.vehicle k ∧ x.pickRank h=x.pickRank k ∧ x.dropRank h=x.dropRank k
  observe := fun _ x => x.toPlan
  value := fun d x => ∑ h, d.probability h *
    ((match d.parent h with
      | none => 0
      | some a => difference d x a) +
     if d.depth h = p.extraDepth then difference d x h else 0)
  sense := .min
end
