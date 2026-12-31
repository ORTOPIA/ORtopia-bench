"""Test whether an already completed route contributes to a future cost.

The tactic lifts outer let bindings into the local context by definitional
equality, keeping the fold functions shared. Each state update on the
short trip has its own checked equality. Forgetting the function bodies
afterwards prevents exponential re-expansion of unrelated branches.
"""

IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Tactic.NormNum")


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all("def " + t + " " in reference for t in (
                "fits", "legal", "issue", "advance", "nextFleet", "price", "fresh", "domain"))
            and all(t in compiled.get("value", "") for t in (
                ".forecastInterval", ".observed", ".forecast", ".pickup",
                ".delivery", ".pending", "List.foldr")))


def source(reference, compiled):
    if not applicable(reference, compiled):
        raise ValueError("expected pickup and delivery folds crossing a forecast time")
    return _PROOF


_PROOF = """
namespace ExposeLets
open Lean Meta Elab Tactic
private partial def move (v r : Expr) (n : Nat) : MetaM Expr := do
  if n == 0 then return ← mkEq v r
  let v ← whnfCore v { zeta := false }
  let e ← if v.isLet then pure v else do
    let some a ← unfoldDefinition? v | throwError "not a definition {v.getAppFn}"
    whnfCore a { zeta := false }
  let .letE name tp val body _ := e.consumeMData | throwError "expected a let at depth {n}"
  withLetDecl name tp val fun x => do
    let p ← move (body.instantiate1 x) r (n-1)
    mkLetFVars #[x] p (usedLetOnly := false)
elab "expose_lets " n:num : tactic => withMainContext do
  let some (_,lhs,rhs) := (← getMainTarget).eq? | throwError "expected an equality"
  let g ← (← getMainGoal).change (← move lhs rhs n.getNat)
  replaceMainGoal [g]
end ExposeLets
namespace Gap
open WholeReference
private abbrev p0 : GParam := ⟨1,2,1⟩
private def d0 : GInput p0 := ⟨fun _ => ⟨0,∅,[]⟩,fun _ => 1,fun _ => 2,
  fun _ => 0,0,3,⟨0,1,2⟩,fun _ => ⟨1,2,2⟩,fun _ => 1⟩
private def a0 : GPlan p0 := ⟨⟨0,1,2⟩,fun _ => ⟨0,1,2⟩⟩
private theorem safe (b : Finset (Person p0)) (l : List (Stop p0)) : fits 2 b l := by
  induction l generalizing b with
  | nil =>
    rw [fits]
    exact le_trans (Finset.card_le_univ b) (by simp [Person, p0])
  | cons s l ih =>
    rw [fits]
    exact ⟨le_trans (Finset.card_le_univ b) (by simp [Person, p0]), ih _⟩


private theorem accept : (gold p0).accepts d0 := by
  change domain d0
  refine ⟨by decide,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [d0,p0,Branch,Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  · norm_num [d0]
  · intro v
    exact ⟨zero_lt_one,rfl,safe _ _⟩
  · intro v w h
    exact (h (Subsingleton.elim _ _)).elim
  · simp [fresh,d0]
  · simp [fresh,d0,p0,Person]
  · exact fun a _ => ⟨fun v => safe _ _,fun h b _ v => safe _ _⟩
end Gap
open Gap WholeReference
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2500000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.refOnly (a := gold p0) (b := submitted p0)
      d0 a0 accept ?_ ?_ (h p0)
    · dsimp only [gold, WholeReference.model,d0,a0,p0]
      norm_num [d0,a0,p0,V,Branch,Person,admissible,legal,issue,
                nextFleet,advance,update,Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    · rintro ⟨y,hy,hp,hv⟩
      change y = a0 at hp
      subst y
      have cost : (gold p0).value d0 a0 = 0 := by
        dsimp only [gold,WholeReference.model,d0,a0,p0]
        norm_num [d0,a0,p0,V,Branch,Person,price,issue,
                  nextFleet,advance,update,Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
      rw [cost] at hv
      refine (fun (charged : (submitted p0).value d0 a0 = 3) => ?_) ?charged
      case charged =>
        expose_lets 6
        intro alpha delay pick drop roll afterCost
        refine (fun (A : roll [] 0 0 1 1 2 pick drop = (2,0,0,3)) => ?_) ?proveStep
        case proveStep =>
          expose_lets 2
          intro step fold
          refine (fun (r : step pick (1,0,0,0,0,0,0,0,false) = (2,1,1,1,1,1,1,0,false)) => ?_) ?proveStep
          case proveStep =>
            norm_num [step,delay,alpha,pick,d0]
          refine (fun (s : step drop (2,1,1,1,1,1,1,0,false) = (3,2,2,0,3,2,0,0,false)) => ?_) ?proveStep
          case proveStep =>
            norm_num [step,delay,alpha,drop,d0]
          clear_value step
          norm_num [List.foldr,r,s]
        let up : Stop p0 := ⟨1,true,2⟩
        let dn : Stop p0 := ⟨1,false,2⟩
        refine (fun (B : ∀ (k l : Nat) (f g : Stop p0),
            (k=0 ∧ l=0) ∨ (k=1 ∧ l=2 ∧ f=up ∧ g=dn) →
            afterCost [] 0 0 1 1 2 pick drop 2 k l f g = 0) => ?_) ?compute
        case compute =>
          intro k l f g which
          expose_lets 4
          intro charge extend pass fold
          refine (fun (r : pass pick (1,0,0,0,false,2,0,0,1) = (2,1,1,1,false,2,0,0,1)) => ?_) ?proveStep
          case proveStep =>
            norm_num [pass,delay,alpha,pick,d0]
          refine (fun (s : pass drop (2,1,1,1,false,2,0,0,1) = (3,2,2,0,false,2,0,0,1)) => ?_) ?proveStep
          case proveStep =>
            norm_num [pass,delay,alpha,drop,d0]
          refine (fun (t : charge up (3,2,2,0,false,2,0,0,1) = (3,2,2,1,false,2,0,0,2)) => ?_) ?proveStep
          case proveStep =>
            norm_num [charge,up,alpha,d0]
          refine (fun (u : charge dn (3,2,2,1,false,2,0,0,2) = (3,2,2,0,false,2,0,0,3)) => ?_) ?proveStep
          case proveStep =>
            norm_num [charge,dn,alpha,d0]
          clear_value pass charge
          rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> norm_num [List.foldr,r,s,t,u]
        clear_value roll afterCost
        have C := B 0 0 pick drop (Or.inl ⟨rfl,rfl⟩)
        have E := B 1 2 up dn (Or.inr ⟨rfl,rfl,rfl,rfl⟩)
        norm_num [d0,a0,p0,V,Branch,Fin.sum_univ_succ,A,C,E]
      rw [charged] at hv
      norm_num at hv
  | exact .unknown
#print axioms finding
#reduce finding.status
end
"""
