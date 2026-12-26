import Proof
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 4800000
noncomputable section
open WholeReference
namespace Strict34
open private WholeReference.graph WholeReference.legal WholeReference.vertices WholeReference.splits WholeReference.cutSize WholeReference.adjacent from WholeReference
open P0435
-- The only actual edge is (0,1); the diagonal entry has no graph meaning.
abbrev p : Parameter := ⟨2,1⟩
def vec (i j : Bool) : Vertex p → Bool := fun v => if v = 0 then i else j
theorem two (F : (Vertex p → Bool) → Prop) :
    (∀ w, F w) ↔ ∀ a b, F (vec a b) := by
  constructor
  · exact fun h _ _ => h _
  · intro h w
    have eq : w = vec (w 0) (w 1) := by
      apply funext
      norm_num [vec,Vertex,p,Fin.forall_fin_succ]
    rw [eq]
    exact h _ _
def d : Input p := ⟨[(0,1)],fun _ => 0,fun w => if w 0 && w 1 then .finite 1 else .top⟩
def x : Plan p := ⟨vec true false,vec false true,fun e => decide (e.1 = e.2)⟩
theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hd : (model p).accepts d := by
    change WholeReference.legal d
    refine ⟨by decide,?_,?_⟩
    · norm_num [d,p]
      decide
    · rw [two]
      intro a b h
      refine ⟨vec true false, ?_⟩
      simp only [WholeReference.splits,two,WholeReference.cutSize,d]
      cases a <;> cases b <;>
        norm_num [vec,Vertex,p,Fin.exists_fin_succ,Bool.forall_bool] at h ⊢
  have hx : (submitted p).feasible d x := by
    apply (Color.constraints d x hd.1).mp
    simp only [gold,WholeReference.model,reference,P0435.global,localAdjacent,WholeReference.graph,two]
    norm_num [vec,x,d,WholeReference.vertices,WholeReference.adjacent,b,sizeI,inside,cut,refEdge,sumI,
      Vertex,p,Fin.forall_fin_succ,Bool.forall_bool]
  intro h
  obtain ⟨y,_,he,_⟩ := ((h p).2 d hd _ _).mpr ⟨_,hx,rfl,rfl⟩
  have bad := congrArg (fun z : Plan p => z.retained (0,0)) he
  change (decide ((0,0) ∈ d.edges) && y.retained (0,0)) = true at bad
  have hn : (0,0) ∉ d.edges := by decide
  rw [decide_eq_false hn] at bad
  exact Bool.false_ne_true bad

end Strict34
end
#print axioms Strict34.separate
