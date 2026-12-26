import Proof
-- status: counter
-- scope: 固定接口反例。正 M=1，路时为 5 的允许弧迫使时钟差至少 4，提交对未列发降组合仍加残余 2 上界，导致不可行。仅在论文要求充分大 M 之外。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Carrier
abbrev par : Parameter := ⟨1,1,1,1⟩
def dataX : Input par :=
  ⟨fun i j => decide (i.val<j.val),fun i _ => decide (i.val=0),fun _ j => decide (j.val=1),
   fun _ j => if j.val=1 then 5 else 0,fun _ _ => 0,1,1,1,1,fun _ => 1,1,fun _ => 0,1⟩
def pathX : Route par :=
  ⟨fun i j => decide (i.val+1=j.val),
   fun _ a b => match a,b with
    | .inl i,.inr _ => decide (i.val=0)
    | .inr _,.inl j => decide (j.val=1)
    | .inl i,.inl j => decide (i.val=1 ∧ j.val=2)
    | _,_ => false,
   true,Sum.elim (fun i => if i.val=0 then 0 else 5) (fun _ => 0),
   Sum.elim (fun i => i.val) (fun _ => 0),
   fun _ => Sum.elim (fun i => if i.val=0 then 0 else i.val+1) (fun _ => 1),
   fun _ => 0,fun _ => 0⟩
def plan : Plan par := fun _ => pathX
theorem good : (model par).accepts dataX := by
  norm_num [model,legal,depot,terminal,dataX,par,Road,Customer,Fin.forall_fin_succ,Fin.isValue]
  decide
theorem yes : (model par).feasible dataX plan := by
  unfold model
  dsimp only
  norm_num [model,plan,pathX,dataX,routeOk,served,airArc,bit,depot,terminal,par,Node,Road,Customer,Drone,WholeReference.Group,
     Fintype.sum_sum_type,Sum.forall,Sum.elim,Fin.sum_univ_succ,Fin.forall_fin_succ,Fin.isValue,Fin.ext_iff]
  decide
theorem noneOK (x : Plan par) : ¬(submitted par).feasible dataX x := by
  intro h
  obtain ⟨g,j⟩ := Carrier.reverse dataX x h
  let y := canon x 0
  let w := g.1 0
  have a := (w.2.2.2.2.2.2.2.2.2.2.1 0 1 rfl).1
  have b := j 0 1 0 0 0
  have pos (v : Bool) : 0 ≤ bit v := by cases v <;> norm_num [bit]
  change y.clock (.inl 0) + 5 - 1*(1-bit (y.truck 0 1)) ≤ y.clock (.inl 1) at a
  change y.clock (.inl 1)-1*(2-bit (y.drone 0 (.inl 1) (.inr 0))-bit (y.drone 0 (.inr 0) (.inl 0))) ≤ y.clock (.inl 0) at b
  linarith [pos (y.truck 0 1),pos (y.drone 0 (.inl 1) (.inr 0)),pos (y.drone 0 (.inr 0) (.inl 0))]
theorem R14 : ¬∀ p:GParam,PlanGraph.Equivalent (model p) (submitted p) := by
  intro g
  obtain ⟨x,h,_⟩ := ((g par).2 dataX good _ _).mp ⟨plan,yes,rfl,rfl⟩
  exact noneOK x h
#print axioms noneOK
theorem R14separation :
    (WholeReference.model par).accepts dataX ∧
    (∃ y, (WholeReference.model par).feasible dataX y) ∧
    ¬ (∃ x, (submitted par).feasible dataX x) := by
  refine ⟨good,⟨plan,yes⟩,?_⟩
  rintro ⟨x,hx⟩
  exact noneOK x hx
end
#print axioms R14
#check R14
#print axioms R14separation
#check R14separation

