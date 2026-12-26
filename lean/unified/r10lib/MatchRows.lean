

/- Decompose a proof into usable facts. Reassemble the target as a proof term,
   without rewriting the whole model by associativity and commutativity. -/
namespace R10Transfer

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
  if t.isAppOfArity ``Iff 2 then
    let l ← mkAppM ``Iff.mp #[h]
    let r ← mkAppM ``Iff.mpr #[h]
    let ss ← store s (← inferType l) l
    let ss ← store ss (← inferType r) r
    return { ss with atoms := ss.atoms.push (t,h) }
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
    -- Reversed sides may use distinct abbreviations for the same domain.
    for (q,h) in s.atoms do
      -- Lean hoists monadic binds out of Boolean expressions. Check the
      -- shape before reading either operand, including on atomic propositions.
      if !q.isAppOfArity ``Eq 3 then continue
      unless ← isDefEqGuarded q.appArg! a do continue
      if ← isDefEqGuarded q.appFn!.appArg! b then return some (← mkEqSymm h)
  if p.isAppOfArity ``Iff 2 then
    if let some h := s.index.find? (mkApp2 (mkConst ``Iff) p.appArg! p.appFn!.appArg!) then
      return some (← mkAppM ``Iff.symm #[h])
  if let some z := s.index.find? (mkConst ``False) then
    return some (← mkFalseElim p z)
  if !p.isForall && !p.isAppOf ``And then
    for (q,h) in s.atoms do
      if p.getAppFn == q.getAppFn && (← isDefEqGuarded q p) then return some h
  return none

/-- Reassemble a guard from introduced assumptions without splitting on cases. -/
private partial def guardProof (s : Facts) (p : Expr) : MetaM (Option Expr) := do
  if let some h := s.index.find? p.cleanupAnnotations then return some h
  let t ← whnf p
  if let some h ← lookup s t then return some h
  if !t.isAppOfArity ``And 2 then return none
  let a := t.appFn!.appArg!
  let b := t.appArg!
  let some l ← guardProof s a | return none
  let some r ← guardProof s b | return none
  return some (mkApp4 (mkConst ``And.intro) a b l r)

private abbrev Binders := Array (Expr × Expr)

/-- A Fin index provides its bound. In the reverse direction only construct
    a Fin when the actual premise proves the ordinary strict Nat bound. -/
private partial def boundedIndex (s : Facts) (dom x : Expr) : MetaM (Facts × Option (Expr × Expr)) := do
  let d := dom.cleanupAnnotations
  if d.isAppOfArity ``And 2 then
    let a := d.appFn!.appArg!
    let b := d.appArg!
    let (s,idx) ← boundedIndex s a (mkApp3 (mkConst ``And.left) a b x)
    if idx.isSome then return (s,idx)
    return ← boundedIndex s b (mkApp3 (mkConst ``And.right) a b x)
  if d.isAppOfArity ``Fin 1 then
    let bound := mkApp2 (mkConst ``Fin.isLt) d.appArg! x
    let next ← store s (← inferType bound) bound
    return (next, some (mkConst ``Nat, mkApp2 (mkConst ``Fin.val) d.appArg! x))
  if d.isAppOfArity ``Nat.lt 2 || (d.isAppOfArity ``LT.lt 4 && (d.getArg! 0).isConstOf ``Nat) then
    let i := d.appFn!.appArg!
    let n := d.appArg!
    if ← isDefEqGuarded d (mkApp2 (mkConst ``Nat.lt) i n) then
      return (s, some (mkApp (mkConst ``Fin) n, mkApp3 (mkConst ``Fin.mk) n i x))
  return (s, none)

/-- Keep the in-order path. Try earlier indices on newly exposed binders,
    and combine guards when a new hypothesis becomes available. -/
private def introduce (s : Facts) (xs : Binders) (dom x : Expr) : MetaM Facts := do
  let assumption ← isProp dom
  let (initial, alternate) ← boundedIndex s dom x
  let mut next := initial
  if assumption then next ← store next dom x
  -- Bound the growth of the rule set even for a long sequence of binders
  -- with identical domains. Further branches can fall back to another tactic.
  let mut matchesLeft := 1024
  for (q,h) in s.rules do
    if matchesLeft == 0 then break
    if ← isDefEqGuarded q.bindingDomain! dom then
      matchesLeft := matchesLeft - 1
      next ← store next (q.bindingBody!.instantiate1 x) (mkApp h x)
    if let some (ty,y) := alternate then
      if ← isDefEqGuarded q.bindingDomain! ty then
        matchesLeft := matchesLeft - 1
        next ← store next (q.bindingBody!.instantiate1 y) (mkApp h y)
  let mut i := if assumption then 0 else s.rules.size
  let mut remaining := 256
  while i < next.rules.size && remaining > 0 do
    let (q,h) := next.rules[i]!
    let fresh := i >= s.rules.size
    i := i + 1
    remaining := remaining - 1
    let d := q.bindingDomain!
    if ← isProp d then
      if let some y ← guardProof next d then
        next ← store next (q.bindingBody!.instantiate1 y) (mkApp h y)
    else if fresh then
      for (ty,y) in xs do
        if remaining == 0 then break
        if h.containsFVar y.fvarId! then continue
        remaining := remaining - 1
        if ← isDefEqGuarded d ty then
          next ← store next (q.bindingBody!.instantiate1 y) (mkApp h y)
  return next

private def spend (fuel : IO.Ref Nat) : MetaM Bool := do
  let n ← fuel.get
  if n == 0 then return false
  fuel.set (n - 1)
  return true

private partial def build (s : Facts) (target : Expr) (xs : Binders)
    (fuel : IO.Ref Nat) : MetaM (Option Expr) := do
  if let some h := s.index.find? target.cleanupAnnotations then return some h
  let t ← whnf target
  if let some h ← lookup s t then return some h
  if t.isAppOfArity ``And 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let some l ← build s a xs fuel | return none
    let some r ← build s b xs fuel | return none
    return some (mkApp4 (mkConst ``And.intro) a b l r)
  if let .forallE n dom body bi := t then
    return ← withLocalDecl n bi dom fun x => do
      let xs := if xs.size < 8 && !(← isProp dom) then xs.push (dom,x) else xs
      let next ← introduce s xs dom x
      let some h ← build next (body.instantiate1 x) xs fuel | return none
      return some (← mkLambdaFVars #[x] h)
  -- Cases use only the local branch, never the original sum. All sibling
  -- alternatives share one budget, including unsuccessful proof attempts.
  if t.isAppOfArity ``Iff 2 then
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let some l ← build s (← mkArrow a b) xs fuel | return none
    let some r ← build s (← mkArrow b a) xs fuel | return none
    return some (← mkAppM ``Iff.intro #[l,r])
  if t.isAppOfArity ``Or 2 then
    if !(← spend fuel) then return none
    let a := t.appFn!.appArg!
    let b := t.appArg!
    if let some h ← build s a xs fuel then return some (mkApp3 (mkConst ``Or.inl) a b h)
    if let some h ← build s b xs fuel then return some (mkApp3 (mkConst ``Or.inr) a b h)
    for (q,h) in s.atoms do
      if !q.isAppOfArity ``Or 2 then continue
      if !(← spend fuel) then return none
      let branch (p : Expr) : MetaM (Option Expr) :=
        withLocalDeclD `h p fun y => do
          let some pr ← build (← store { s with atoms := s.atoms.filter fun v => v.1 != q } p y) t xs fuel | return none
          return some (← mkLambdaFVars #[y] pr)
      let some l ← branch q.appFn!.appArg! | continue
      let some r ← branch q.appArg! | continue
      return some (← mkAppM ``Or.elim #[h,l,r])
  if t.isAppOfArity ``Exists 2 then
    let ty := t.appFn!.appArg!
    for (q,h) in s.atoms do
      if !q.isAppOfArity ``Exists 2 then continue
      if !(← spend fuel) then return none
      if !(← isDefEqGuarded q.appFn!.appArg! ty) then continue
      let branch : Option Expr ← withLocalDeclD `x ty fun x => do
        let p := (mkApp q.appArg! x).headBeta
        withLocalDeclD `h p fun y => do
          let some pr ← build (← store { s with atoms := s.atoms.filter fun v => v.1 != q } p y) (mkApp t.appArg! x).headBeta xs fuel | return none
          let intro := mkApp4 (mkConst ``Exists.intro t.getAppFn.constLevels!) ty t.appArg! x pr
          return some (← mkLambdaFVars #[x,y] intro)
      if let some pr := branch then return some (← mkAppM ``Exists.elim #[h,pr])
  return none

elab "match_rows " h:ident : tactic => withMainContext do
  let h := mkFVar (← getFVarId h)
  let target ← instantiateMVars (← getMainTarget)
  let s ← store {} (← instantiateMVars (← inferType h)) h
  let fuel ← IO.mkRef (800 : Nat)
  let some proof ← build s target #[] fuel | do
    let mut remaining := #[target]
    for _ in [:120] do
      let some head := remaining.back? | break
      remaining := remaining.pop
      let goal ← whnf head
      if goal.isAppOfArity ``And 2 then
        remaining := (remaining.push goal.appArg!).push goal.appFn!.appArg!
      else
        let more ← IO.mkRef (80 : Nat)
        if (← build s goal #[] more).isNone then
          throwError "missing row {goal}"
    throwError "no matching constraint"
  unless ← isDefEqGuarded (← inferType proof) target do
    throwError "constraint type mismatch"
  closeMainGoal proof


end R10Transfer
