noncomputable section
namespace SignedColumns
open ModelJudge

-- Coordinate change for a maximization expressed as a negated minimum.
-- Changing the direction without changing every feasible value will fail.
def orient (a b : Sense) (v : ℝ) := if a = b then v else -v

theorem roundTrip (a b : Sense) (v : ℝ) :
    orient b a (orient a b v) = v := by
  cases a <;> cases b <;> simp [orient]

def decoded (p : GParam) : Model (GInput p) (GPlan p) ℝ :=
  { submitted p with
    sense := (WholeReference.model p).sense
    observe := fun d y => Columns.decode d ((submitted p).observe d y)
    value := fun d y => orient (submitted p).sense (WholeReference.model p).sense
      ((submitted p).value d y) }

theorem value {p : GParam} (d : GInput p) (x : GPlan p)
    (h : (submitted p).feasible d x) :
    (decoded p).value d x = (gold p).value d (Columns.decode d x) := by
  have s := Columns.score d x h
  change Effective.cost (gold p) d (Columns.decode d x) = Effective.cost (submitted p) d x at s
  change orient (submitted p).sense (gold p).sense ((submitted p).value d x) = _
  unfold Effective.cost at s
  cases a : (gold p).sense <;> cases b : (submitted p).sense <;>
    simp [a,b,orient] at s ⊢ <;> linarith

theorem recover (p : GParam) :
    PlanGraph.Equivalent (WholeReference.model p) (decoded p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    have he := Columns.fixed d x hx
    have hs := (Columns.feas d x).mp (by rw [he]; exact hx)
    exact ⟨x,hs,he,(value d x hs).trans (congrArg ((gold p).value d) he)⟩
  · intro d _ x hx
    exact ⟨Columns.decode d x,(Columns.feas d x).mpr hx,rfl,(value d x hx).symm⟩

-- The primal branch maximizes revenue. Check the direction on the
-- submitted model before any reorientation of its reported values.
theorem primalSense (p : GParam) (b : p.primal = true) :
    (WholeReference.model p).sense = .max ∧ (submitted p).sense = .min := by
  exact ⟨by simp [WholeReference.model,b],rfl⟩

theorem rawMismatch :
    ¬ ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  let p : GParam := ⟨1,1,0,fun _ => 1,true⟩
  intro h
  have same := (h p).1
  rw [(primalSense p rfl).1,(primalSense p rfl).2] at same
  cases same

end SignedColumns
end
#print axioms SignedColumns.roundTrip
#print axioms SignedColumns.value
#print axioms SignedColumns.recover
#print axioms SignedColumns.primalSense
#print axioms SignedColumns.rawMismatch
