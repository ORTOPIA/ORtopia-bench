import Reference
namespace Probe
open Contract Pilot
abbrev p : Parameter :=
  ⟨⟨Int, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
   1, 1, 1⟩
def d : Data p where
  demand := fun _ => 1
  income := fun _ => 1
  cost := fun _ _ => 1
  penalty := fun _ => 1
  capacity := fun _ => 1
  uses := fun _ _ => true
def x : Decision p where
  flow := fun _ _ => 1
  shortage := fun _ => 1

/-- Ship the complete order along the unique path, exactly at capacity. -/
def full : Decision p where
  flow := fun _ _ => 1
  shortage := fun _ => 0

theorem fullAttains :
    ModelJudge.Attains (asModel p (Reference.model p)) d (full.flow, full.shortage)
      ((Reference.model p).objective d full) := by
  apply ModelJudge.attainsOfFeasible (asModel p (Reference.model p)) d full trivial
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · intro _; rfl
  · intro _; exact Int.le_refl _
  · intro _ _; exact ⟨1, rfl⟩
  · intro _; exact ⟨0, rfl⟩

theorem eq_of_plan (y : Decision p)
    (hp : (y.flow, y.shortage) = (full.flow, full.shortage)) : y = full := by
  cases y with
  | mk flow shortage =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rfl
end Probe
