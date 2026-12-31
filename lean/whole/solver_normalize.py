"""Certify finite indicator constraints by bidirectional plan transfer.

The search uses syntactic features to choose a route. Input facts come only
from the pinned reference and Lean checks both inclusions for all plans.
"""
import re

from whole.open_helpers import TACTIC
from whole.solver_transfer import helpers


IMPORTS = (
    "Mathlib.Algebra.Order.BigOperators.Group.Finset",
    "Mathlib.Algebra.BigOperators.Fin",
    "Mathlib.Data.Real.Basic",
    "Mathlib.Tactic.Linarith",
)


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return ("∑" in reference and "Bool" in reference and "if " in rows
            and ("∑" in rows or "∀" in rows))


def source(reference, compiled):
    """Only trusted reference names may enter the generated tactics."""
    private = re.findall(r"^private (?:noncomputable )?def ([A-Za-z][A-Za-z0-9_]*)\s", reference, re.M)
    public = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    names = ", ".join(dict.fromkeys(private))
    code = _BODY.replace("@defs@", public)
    for local in ("facts", "hx"):
        opening = f"ortopia_open {local} [{names}]" if names else "skip"
        code = code.replace(f"@open_{local}@", opening)
    return (TACTIC if private else "") + code


_BODY = """
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open scoped BigOperators

namespace OrtopiaDerive
open Lean Meta Elab Tactic

-- Preserve internal conjunctions too. A guard may require a whole block of rows.
private partial def parts (h : Expr) (fuel : Nat) : MetaM (Array Expr) := do
  let t ← inferType h
  if fuel == 0 || !(t.isAppOfArity ``And 2) then return #[h]
  let l ← parts (← mkAppM ``And.left #[h]) (fuel - 1)
  let r ← parts (← mkAppM ``And.right #[h]) (fuel - 1)
  return #[h] ++ l ++ r

-- Instantiate any matching reference rule ∀ y, P y → Q y at the
-- current plan. Only add Q x when P x has a proof among the source rows.
elab "ortopia_derive " result:ident " from " domain:ident " with " plan:ident
    " using " feasible:ident : tactic => withMainContext do
  let hd := mkFVar (← getFVarId domain)
  let x := mkFVar (← getFVarId plan)
  let hx := mkFVar (← getFVarId feasible)
  let xt ← inferType x
  let mut facts := hx
  for h in (← parts hd 24) do
    let t ← inferType h
    let .forallE _ dom _ _ := t | continue
    unless ← isDefEqGuarded dom xt do continue
    let rule := mkApp h x
    let body ← inferType rule
    let .forallE _ guard _ _ := body | do
      facts ← mkAppM ``And.intro #[facts, rule]
      continue
    if ← isProp guard then
      for premise in (← parts hx 24) do
        if ← isDefEqGuarded (← inferType premise) guard then
          facts ← mkAppM ``And.intro #[facts, mkApp rule premise]
          break
    else
      facts ← mkAppM ``And.intro #[facts, rule]
  let g ← (← getMainGoal).assert result.getId (← inferType facts) facts
  let (_,g) ← g.intro1P
  replaceMainGoal [g]

-- For an unresolved scalar bound, specialize compatible source rows at
-- the indices just introduced. Each row remains a fully typed proof.
elab "ortopia_rows " result:ident " from " source:ident : tactic => withMainContext do
  let id ← getFVarId source
  let mut indices := #[]
  let mut active := false
  for localDecl in ← getLCtx do
    if active && !localDecl.isImplementationDetail then
      indices := indices.push (localDecl.toExpr, localDecl.type)
    if localDecl.fvarId == id then active := true
  let mut rows := mkConst ``True.intro
  for h in (← parts (mkFVar id) 48) do
    let mut row := h
    let mut t ← inferType row
    for (e,ty) in indices do
      let .forallE _ dom body _ := t | break
      unless ← isDefEqGuarded dom ty do continue
      row := mkApp row e
      t := body.instantiate1 e
    if t.isAppOf ``LE.le || t.isAppOf ``LT.lt || t.isAppOf ``Eq then
      rows ← mkAppM ``And.intro #[rows, row]
  let g ← (← getMainGoal).assert result.getId (← inferType rows) rows
  let (_,g) ← g.intro1P
  replaceMainGoal [g]
end OrtopiaDerive

private theorem ortopiaTotal {n : ℕ} (b : Bool) (f : Fin n → Bool) :
    ((n : ℝ) * (if b then (1 : ℝ) else 0) ≤ ∑ i, if f i then (1 : ℝ) else 0) ↔
      ∀ i, (if b then (1 : ℝ) else 0) ≤ (if f i then (1 : ℝ) else 0) := by
  have hc : (n : ℝ) * (if b then (1 : ℝ) else 0) = ∑ _i : Fin n, (if b then (1 : ℝ) else 0) := by simp
  rw [hc]
  constructor
  · intro h i
    by_contra hn
    cases b with
    | false => exact hn (by cases hf : f i <;> simp)
    | true =>
      apply not_lt_of_ge h
      apply Finset.sum_lt_sum
      · intro j _
        split <;> simp
      · exact ⟨i, Finset.mem_univ i, lt_of_not_ge hn⟩
  · intro h
    exact Finset.sum_le_sum (fun i _ => h i)

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1600000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, ?_⟩
      · dsimp only [@defs@] at hd hx ⊢
        ortopia_derive facts from hd with x using hx
        @open_facts@
        try simp only [ge_iff_le, min_comm, ortopiaTotal, forall_and, zero_sub, sub_add_eq_add_sub] at facts ⊢
        all_goals
          first
          | ortopia_from facts
          | repeat' apply And.intro
            all_goals
              first
              | ortopia_from facts
              | intros
                ortopia_rows rows from facts
                linarith only [rows]
      · dsimp only [@defs@]
        all_goals
          @open_hx@
          first | rfl | simp only [sub_eq_add_neg, add_comm, add_assoc, add_left_comm, mul_comm]
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
