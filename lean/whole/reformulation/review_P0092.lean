open WholeReference
namespace RecoverySegment
def pathTime (n : Nat) : ℝ := 400 - (10:ℝ) * (10 + 25) + n * (10 + 25)
theorem crossing :
    0 ≤ pathTime 0 ∧ pathTime 0 < 100 ∧ 100 ≤ pathTime 9 ∧
    pathTime 10 = 400 ∧ (400:ℝ) - 205 ≥ 100 ∧
    (∀ n, pathTime (n+1) = pathTime n + (10+25)) := by
  norm_num [pathTime]
  intro n
  ring
end RecoverySegment

/-- Scope is the service-start restriction and its comparison with entering
    the interrupted section. This does not assert a full fleet schedule. -/
theorem effective (p : GParam) (d : GInput p) :
    (∀ (x : (submitted p).Raw d), (submitted p).feasible d x →
      ∀ r (i : Fin (x.1.timetable r).length),
      ((x.1.timetable r).get i).phase = Phase.regular →
      d.interruption + d.duration ≤ (x.2.2.1 true r i.val 0).2.2.1) ∧
    (0 ≤ RecoverySegment.pathTime 0 ∧ RecoverySegment.pathTime 0 < 100 ∧
      100 ≤ RecoverySegment.pathTime 9 ∧ RecoverySegment.pathTime 10 = 400 ∧
      (400:ℝ) - 205 ≥ 100 ∧
      (∀ n, RecoverySegment.pathTime (n+1) = RecoverySegment.pathTime n + (10+25))) := by
  refine ⟨?_,RecoverySegment.crossing⟩
  intro x hx r i hreg
  have h := (hx.2.2.2.2.2.2.2.2.1 r i.val i.isLt).2
  apply h
  rw [(hx.1 r).1 i]
  exact hreg
end
#print axioms effective
