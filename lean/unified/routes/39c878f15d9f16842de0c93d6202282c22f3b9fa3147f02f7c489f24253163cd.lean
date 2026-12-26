import Proof
-- status: counter
-- scope: 按原车号的整模反例。两车只启第二辆且真实完成一对取送；按车号置换不直接否定目标重构。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
abbrev par : Parameter := ⟨1,2⟩
def data : Input par :=
  ⟨fun _ _ => 1,fun _ => 0,fun _ => 10,fun _ => 0,fun _ => 1,fun _ => 10,1,1,1,
   fun i => (i.val:ℝ)+1,fun _ => 1⟩
def route : Route par := ⟨[(.pickup 0,1),(.drop 0,2)],3⟩
def plan : Plan par := fun k => if k.val=0 then none else some route
theorem good : (model par).accepts data := by
  refine ⟨fun _ _ => by norm_num [data],fun _ => by norm_num [data],fun _ => by norm_num [data],
    by norm_num[data],by norm_num[data],fun _ => by norm_num[data],by norm_num[data],?_⟩
  intro i j h
  exact add_lt_add_right (Nat.cast_lt.mpr h) 1
theorem yes : (model par).feasible data plan := by
  constructor
  · intro k r h
    unfold plan at h
    split at h
    · contradiction
    · cases h
      norm_num [legalRoute,route,walk,link,distanceAt,data]
  · intro j
    norm_num [countAt,plan,Fin.sum_univ_succ,Fin.isValue]
    split <;> decide
theorem R14 : ¬∀ p:GParam,PlanGraph.Equivalent (model p) (submitted p) := by
  intro g
  obtain ⟨x,h,hp,_⟩ := ((g par).2 data good plan _).mp ⟨plan,yes,rfl,rfl⟩
  change x=plan at hp
  subst x
  have e := h.1.2 (1 : Fin 2) (0 : Fin 2)
  exact e ⟨True.intro,by decide⟩
end
#print axioms R14
#check R14

