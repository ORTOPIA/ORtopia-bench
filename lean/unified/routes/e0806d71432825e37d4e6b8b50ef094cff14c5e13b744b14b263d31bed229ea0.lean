import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p

namespace OrtopiaOpen
open Lean Meta Elab Tactic
private def expandSelected (target : Expr) (ids : List String) : MetaM Expr :=
  Meta.transform target (pre := fun e => do
    if let .const c _ := e.getAppFn then
      if let some user := privateToUserName? c then
        if ids.contains user.toString then
          if let some v ← unfoldDefinition? e then return .visit v
    return .continue)
elab "ortopia_open " id:ident " [" ns:ident,* "]" : tactic => withMainContext do
  let names := ns.getElems.toList.map fun i =>
    if i.getId.isAtomic then "WholeReference." ++ i.getId.toString else i.getId.toString
  let localId ← getFVarId id
  let typ ← inferType (mkFVar localId)
  let g ← (← getMainGoal).changeLocalDecl localId (← expandSelected typ names)
  let g ← g.withContext do g.change (← expandSelected (← g.getType) names)
  replaceMainGoal [g]
end OrtopiaOpen

namespace BusinessGraph
open ModelJudge
variable {I J P Q V : Type}

/-- The encoder is total on the original instances. The decoder can read
    private variables, but cannot alter their feasibility or objective. -/
def Across (a : Model I P V) (b : Model J Q V) (encode : I → J)
    (decode : (d : I) → b.Raw (encode d) → P) : Prop :=
  a.sense = b.sense ∧ ∀ d, a.accepts d → ∀ plan val,
    PlanGraph.Reachable a d plan val ↔
      ∃ y : b.Raw (encode d), b.feasible (encode d) y ∧
        decode d y = plan ∧ b.value (encode d) y = val

theorem viaEncoding (a : Model I P V) (b : Model J Q V) (encode : I → J)
    (decode : (d : I) → b.Raw (encode d) → P)
    (proof : PlanGraph.Equivalent a
      { Raw := fun i => b.Raw (encode i)
        accepts := fun i => b.accepts (encode i)
        feasible := fun i => b.feasible (encode i)
        observe := decode
        value := fun i => b.value (encode i)
        sense := b.sense }) : Across a b encode decode := proof

/-- Some input formats admit multiple encodings (e.g. a permutation of
    records or a choice of padding). The association is fixed by the judge;
    prove coverage and preserve each observable for EVERY related encoding.
    There is no equality of input types, no converse coverage of irrelevant
    encodings, and no test on the mere intersection of the two domains. -/
structure Related (a : Model I P V) (b : Model J Q V) (same : I → J → Prop)
    (decode : I → (j : J) → b.Raw j → P) : Prop where
  covers : ∀ i, a.accepts i → ∃ j, same i j
  sense : a.sense = b.sense
  graph : ∀ i, a.accepts i → ∀ j, same i j → ∀ plan val,
    PlanGraph.Reachable a i plan val ↔
      ∃ y : b.Raw j, b.feasible j y ∧ decode i j y = plan ∧ b.value j y = val

theorem ofRelated {a : Model I P V} {b : Model J Q V} {same : I → J → Prop}
    {decode : I → (j : J) → b.Raw j → P}
    (rel : Related a b same decode) (encode : I → J)
    (represents : ∀ d, a.accepts d → same d (encode d)) :
    Across a b encode (fun d => decode d (encode d)) :=
  ⟨rel.sense, fun d hd => rel.graph d hd (encode d) (represents d hd)⟩

end BusinessGraph

namespace RecoverOrder
def output (p : GParam) := { submitted p with
  observe := fun _ y => (⟨y.1, y.2.1, y.2.2⟩ : GPlan p) }
theorem curve (q m : ℝ) :
    (if q - m ≤ -1 then q else if q - m ≥ 1 then m else m - ((1-(q-m))*(1-(q-m)))/4) =
    (if q ≤ m - 1 then q else if m + 1 ≤ q then m else m - (m + 1 - q)^2 / 4) := by
  simp only [show (q - m ≤ -1) = (q ≤ m - 1) by apply propext; constructor <;> intro h <;> linarith,
      show (q - m ≥ 1) = (m + 1 ≤ q) by apply propext; constructor <;> intro h <;> linarith,
      show (1-(q-m))*(1-(q-m)) = (m+1-q)^2 by ring]
theorem orderEquivalent (p : GParam) : PlanGraph.Equivalent (gold p) (output p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    refine ⟨(x.subsidy,x.price,x.units), ?_, rfl, ?_⟩
    · simp only [gold,WholeReference.model,output,submitted,curve] at hx ⊢
      ortopia_open hx [admitted, profit, sales]
      obtain ⟨a,⟨b,c,e⟩,q,r⟩ := hx
      exact ⟨⟨a,c,b,e⟩,fun h k hk => r h k ⟨hk.2.1,hk.1,hk.2.2⟩,q⟩
    · simp only [gold,WholeReference.model,output,submitted,curve]
      rfl
  · intro d hd y hy
    refine ⟨⟨y.1,y.2.1,y.2.2⟩, ?_, rfl, ?_⟩
    · simp only [gold,WholeReference.model,output,submitted,curve] at hy ⊢
      ortopia_open hy [admitted, profit, sales]
      obtain ⟨⟨a,c,b,e⟩,r,q⟩ := hy
      exact ⟨a,⟨b,c,e⟩,q,fun h k hk => r h k ⟨hk.2.1,hk.1,hk.2.2⟩⟩
    · simp only [gold,WholeReference.model,output,submitted,curve]
      rfl
end RecoverOrder


theorem verifiedAcross (p : GParam) :
    BusinessGraph.Across (gold p) (submitted p) id (fun _ y => (⟨y.1,y.2.1,y.2.2⟩ : GPlan p)) :=
  BusinessGraph.viaEncoding _ _ _ _ (RecoverOrder.orderEquivalent p)
end
#print axioms verifiedAcross

#check verifiedAcross

#check verifiedAcross
