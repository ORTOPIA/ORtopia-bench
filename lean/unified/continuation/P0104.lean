import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
elab "expandHidden " n:ident : tactic => do
  let nm := Lean.Name.num `_private.WholeReference 0 ++ n.getId
  Lean.Elab.Tactic.deltaTarget #[nm]

private abbrev p : Parameter := ⟨1,0,0,1⟩
private def zeroT : Tariff := ⟨(0,0),[]⟩
private def d : Input p := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => false,fun _ _ => false,
 fun _ _ => false,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,
 fun _ _ _ => 1,fun _ _ => 0,fun _ _ => 1,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
 fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => zeroT,fun _ _ _ => zeroT,fun _ _ => zeroT⟩
private def x : Plan p := ⟨fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 1,fun _ _ => 0,
 fun _ _ _ _ => 0,fun _ _ => 0,fun _ _ _ b => if b then 0 else 1,fun _ _ _ => false,
 fun _ => 0,fun _ _ _ => 0,fun _ _ => 0,fun _ => 0⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by
    norm_num [model,d,p]
  have hx : (model p).feasible d x := by
    refine ⟨fun e => Fin.elim0 e,?_,fun g => Fin.elim0 g⟩
    expandHidden WholeReference.nodal
    expandHidden WholeReference.between
    expandHidden WholeReference.cost
    norm_num [d,x,p,E,G,zeroT]
  obtain ⟨⟨y,z⟩,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = x at eq
  subst y
  have bad := hy.2.2.2.2.2.2.2.2.2.1 none 0 false
  norm_num [d,x,p] at bad
#print axioms verified
end
