import Proof
-- status: counter
-- scope: 接口反例。零线路实例，参考可行，提交要求存在末事件。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Metro
def n : Parameter := ⟨0,Fin.elim0,1,1,Fin.elim0⟩
def data : Input n :=
  ⟨fun _ => 1,(fun l => Fin.elim0 l),(fun l => Fin.elim0 l),(fun l => Fin.elim0 l),(fun l => Fin.elim0 l),(fun l => Fin.elim0 l),(fun l => Fin.elim0 l),(fun l => Fin.elim0 l),(fun l => Fin.elim0 l),
    fun _ => (fun l => Fin.elim0 l),fun _ => (fun l => Fin.elim0 l),(fun l => Fin.elim0 l),(fun l => Fin.elim0 l),1,1,1⟩
def plan : Plan n := ⟨(fun l => Fin.elim0 l),(fun l => Fin.elim0 l),fun _ => (fun l => Fin.elim0 l),fun _ => (fun l => Fin.elim0 l),fun _ => (fun l => Fin.elim0 l)⟩
theorem good : (model n).accepts data := by
  change valid data
  simp [valid,data,n,Sc,Line]
theorem yes : (model n).feasible data plan :=
  ⟨⟨fun l => Fin.elim0 l,fun l => Fin.elim0 l⟩,fun _ l => Fin.elim0 l,fun _ l => Fin.elim0 l⟩
theorem R14 : ¬ ∀ p : GParam,PlanGraph.Equivalent (model p) (submitted p) := by
  intro e
  obtain ⟨⟨x,w,f⟩,h,_,_⟩ := ((e n).2 data good _ _).mp ⟨plan,yes,rfl,rfl⟩
  have h' := (bind data x w f).mp h
  have a : evt data x f := h'.2.2.2.2.2.2.2.2.2.2.1.1
  rcases a with ⟨l,_⟩|⟨l,_⟩|⟨l,_⟩ <;> exact Fin.elim0 l
theorem R14separation :
    (WholeReference.model n).accepts data ∧
    (∃ y, (WholeReference.model n).feasible data y) ∧
    ¬ (∃ x, (submitted n).feasible data x) := by
  refine ⟨good,⟨plan,yes⟩,?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨x,w,f⟩ := x
  have h' := (bind data x w f).mp hx
  have a : evt data x f := h'.2.2.2.2.2.2.2.2.2.2.1.1
  rcases a with ⟨l,_⟩|⟨l,_⟩|⟨l,_⟩ <;> exact Fin.elim0 l
end
#print axioms R14
#check R14
#print axioms R14separation
#check R14separation

