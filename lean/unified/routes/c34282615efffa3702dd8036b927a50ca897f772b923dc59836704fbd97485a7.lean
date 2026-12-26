import Proof
-- status: counter
-- scope: 接口反例。负密度被参考输入许可，原业务的非负密度与空箱系数下已有原稿双向证明。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Supply
abbrev par : Parameter := ⟨1,0,1,0,0,1,1⟩
def inp : Input par :=
  ⟨fun _ => 1,fun _ => 0,fun _ => -1,fun _ => 1,fun _ => 1,fun _ => 2,fun _ => 0,0,
  fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,0,0,1,1,fun _ _ => 0,fun _ => 0,
  fun _ _ => 0,1,1,1,fun _ _ => 0,fun _ _ => 1,fun _ _ => 0,fun _ => -1,fun _ => 1,fun _ => 0⟩
def sol : Plan par :=
  ⟨fun _ => ces,fun _ _ m => decide (m=ces),fun _ _ m => if m=ces then 1/2 else 0,fun _ => 0,
  fun _ _ => 0,fun _ => false,fun _ _ => true,fun _ => 0,fun _ _ => 0,fun _ _ => 0,
  fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩
theorem ok : (model par).accepts inp := by norm_num [model,par,inp]
theorem sub : (submitted par).feasible inp sol := by
  unfold submitted
  dsimp only
  have n1 : (1 : Fin 3) ≠ 2 := by decide
  have n2 : (2 : Fin 3) ≠ 1 := Ne.symm n1
  norm_num [n1,n2,submitted,inp,sol,par,ces,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.isValue]
  all_goals first | decide | norm_num [Fin.ext_iff]
theorem no : ¬ (model par).feasible inp sol := by
  intro h
  have q := ((Supply.rows inp sol).mp h).2 0 0
  norm_num [inp,sol,weight,ces] at q
theorem R14 : ¬ ∀ p : GParam,PlanGraph.Equivalent (model p) (submitted p) := by
  intro e
  obtain ⟨x,h,e,_⟩ := ((e par).2 inp ok sol _).mpr ⟨sol,sub,rfl,rfl⟩
  change x=sol at e
  exact no (e ▸ h)
def closedGate : Input par := {inp with gateCapacity:=0}
theorem yesGate : (submitted par).feasible closedGate sol := by
  unfold submitted
  dsimp only
  have n1 : (1 : Fin 3) ≠ 2 := by decide
  have n2 : (2 : Fin 3) ≠ 1 := Ne.symm n1
  norm_num [n1,n2,submitted,closedGate,inp,sol,par,ces,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.isValue]
  all_goals first | decide | norm_num [Fin.ext_iff]
theorem R14separation :
    (model par).accepts closedGate ∧
    (∃ x,(submitted par).feasible closedGate x) ∧
    ¬ (∃ x,(model par).feasible closedGate x) := by
  refine ⟨ok,⟨_,yesGate⟩,?_⟩
  rintro ⟨x,h⟩
  have nz (j : Day par) : (∑ m,x.quantity 0 j m) ≤ 0 := by
    have t := (h.2.2.1 j).1
    have vol := (h.1 0 j).2.2.1
    have c := ((Supply.rows closedGate x).mp h).2 0 j
    have e : (∑ m,x.quantity 0 j m) = x.quantity 0 j ftl+x.quantity 0 j ces+x.quantity 0 j ltl :=
      Fin.sum_univ_three _
    rw [e]
    have r : (x.trucks 0 j:ℝ) ≤ 0 := by
      simpa [Supplier,closedGate,par,Fin.sum_univ_succ] using t
    norm_num [closedGate,inp,weight,emptyWeight] at vol c
    linarith [c.1,c.2.1]
  have q := (h.2.1 0).1
  exact (not_le.mpr zero_lt_one) (q ▸ Finset.sum_nonpos fun j _ => nz j)
end
#print axioms R14
#check R14
#print axioms R14separation
#check R14separation

