import Proof
-- status: decoder
-- scope: 禁用列补零，原始分支将最小化负收益还原为最大化收益，对偶分支保持原值。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Columns
def decoded (p : GParam) := {submitted p with
  observe := fun d x => decode d x
  value := fun d x => if p.primal then -(submitted p).value d x else (submitted p).value d x
  sense := if p.primal then ModelJudge.Sense.max else ModelJudge.Sense.min}
theorem fee {p : GParam} (d : GInput p) (x : GPlan p) (h : (submitted p).feasible d x) :
    (gold p).value d (decode d x) = (decoded p).value d x := by
  have a := Columns.score d x h
  by_cases hp : p.primal = true
  · simp only [Effective.cost,output,gold,WholeReference.model,submitted,decoded,hp,if_true] at a ⊢
    exact neg_eq_iff_eq_neg.mp a
  · simp only [Effective.cost,output,gold,WholeReference.model,submitted,decoded,hp,if_false] at a ⊢
    exact a
theorem R14 : ∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (decoded p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    have e := Columns.fixed d x h
    have u := (Columns.feas d x).mp (by rw [e]; exact h)
    have q := fee d x u
    rw [e] at q
    exact ⟨x,u,e,q.symm⟩
  · exact fun d _ x h => ⟨decode d x,(Columns.feas d x).mpr h,rfl,fee d x h⟩
end
#print axioms R14
#check R14

