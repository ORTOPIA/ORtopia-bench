import Lean

/- Decompose a proof into usable facts. Reassemble the target as a proof term,
   without rewriting the whole model by associativity and commutativity. -/
namespace OrtopiaTransfer

open Lean Meta Elab Tactic

private structure Facts where
  index : ExprMap Expr := {}
  atoms : Array (Expr × Expr) := #[]
  rules : Array (Expr × Expr) := #[]

private partial def store (s : Facts) (p h : Expr) : MetaM Facts := do
  let p := p.cleanupAnnotations
  if s.index.contains p then return s
  let t ← whnf p
  let s := { s with index := (s.index.insert p h).insert t h }
  if t.isAppOfArity ``And 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let s ← store s a (mkApp3 (mkConst ``And.left) a b h)
    store s b (mkApp3 (mkConst ``And.right) a b h)
  else if t.isForall then
    return { s with rules := s.rules.push (t,h) }
  else
    return { s with atoms := s.atoms.push (t,h) }

private def lookup (s : Facts) (p : Expr) : MetaM (Option Expr) := do
  if let some h := s.index.find? p then return some h
  if p.isConstOf ``True then return some (mkConst ``True.intro)
  if p.isAppOfArity ``Eq 3 then
    let a := p.appFn!.appArg!
    let b := p.appArg!
    if let some h := s.index.find? (mkApp2 p.appFn!.appFn! b a) then
      return some (← mkEqSymm h)
    if ← isDefEqGuarded a b then return some (← mkEqRefl a)
  if p.isAppOfArity ``Iff 2 then
    if let some h := s.index.find? (mkApp2 (mkConst ``Iff) p.appArg! p.appFn!.appArg!) then
      return some (← mkAppM ``Iff.symm #[h])
  if !p.isForall && !p.isAppOf ``And then
    for (q,h) in s.atoms do
      if p.getAppFn == q.getAppFn && (← isDefEqGuarded q p) then return some h
  return none

private partial def build (s : Facts) (target : Expr) : MetaM Expr := do
  if let some h := s.index.find? target.cleanupAnnotations then return h
  let t ← whnf target
  if let some h ← lookup s t then return h
  if t.isAppOfArity ``And 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    return mkApp4 (mkConst ``And.intro) a b (← build s a) (← build s b)
  if let .forallE n dom body bi := t then
    return ← withLocalDecl n bi dom fun x => do
      let mut next := s
      if ← isProp dom then next ← store next dom x
      for (q,h) in s.rules do
        if ← isDefEqGuarded q.bindingDomain! dom then
          next ← store next (q.bindingBody!.instantiate1 x) (mkApp h x)
      mkLambdaFVars #[x] (← build next (body.instantiate1 x))
  throwError "no matching constraint"

elab "ortopia_from " h:ident : tactic => withMainContext do
  let h := mkFVar (← getFVarId h)
  let target ← instantiateMVars (← getMainTarget)
  let s ← store {} (← instantiateMVars (← inferType h)) h
  let proof ← build s target
  unless ← isDefEqGuarded (← inferType proof) target do
    throwError "constraint type mismatch"
  closeMainGoal proof

/-- Local effort allowance. On failure, the surrounding first/solve restores
    the proof state and can try another proof. Never increase an outer limit. -/
elab "ortopia_try " n:num " => " body:tacticSeq : tactic => do
  let now ← IO.getNumHeartbeats
  let ctx ← readThe Core.Context
  let budget := n.getNat * 1000
  let limit := if ctx.maxHeartbeats == 0 then budget
               else min budget (ctx.maxHeartbeats - (now - ctx.initHeartbeats))
  if limit == 0 then throwError "no local effort remaining"
  withCatchingRuntimeEx do
    try
      withTheReader Core.Context (fun c => {c with initHeartbeats := now, maxHeartbeats := limit}) do
        withoutCatchingRuntimeEx <| withoutRecover <| evalTactic body
        unless (← getUnsolvedGoals).isEmpty do throwError "open goals"
    catch ex =>
      if !ex.isMaxHeartbeat then throw ex
      throwError "local proof effort exhausted"

end OrtopiaTransfer
