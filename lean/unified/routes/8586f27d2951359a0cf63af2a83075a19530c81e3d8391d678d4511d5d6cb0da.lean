import Proof
set_option autoImplicit false
namespace Exact538
open Blind
variable {p : GParam}

/-- Every public history is exactly one finite ordered list. The induction
    rule is already a conjunct of the fixed reference input predicate. -/
theorem histories (d : GInput p) (hd : (gold p).accepts d) :
    Function.Bijective (encode d) := by
  refine ⟨uniqueHist d hd, ?_⟩
  have ind := hd.2.2.2.2.1
  apply ind (fun h => ∃ l : H p, encode d l = h)
  refine ⟨⟨[], rfl⟩, ?_⟩
  rintro _ i j ⟨l,rfl⟩
  exact ⟨l ++ [(i,j)], step d l i j⟩

theorem strategies (d : GInput p) (hd : (gold p).accepts d) (T : Type) :
    Function.Bijective (fun f : p.Hist → T => fun l : H p => f (encode d l)) := by
  let e := Equiv.ofBijective _ (histories d hd)
  constructor
  · intro f g eq
    funext h
    obtain ⟨l,rfl⟩ := (histories d hd).2 h
    exact congrFun eq l
  · intro g
    refine ⟨fun h => g (e.symm h), ?_⟩
    funext l
    exact congrArg g (e.symm_apply_apply l)

theorem result (q : GParam) :
    PlanGraph.Equivalent (gold q) (submitted q) ∧
    ∀ d : GInput q, (gold q).accepts d → Function.Bijective (encode d) :=
  ⟨effective q, fun d h => histories d h⟩
end Exact538
#check Exact538.histories
#print axioms Exact538.histories
#check Exact538.strategies
#print axioms Exact538.strategies
#check Exact538.result
#print axioms Exact538.result
