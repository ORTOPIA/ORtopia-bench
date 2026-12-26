import Lean

/- Build reusable rules out of certified statements. The kernel checks
   every new declaration. No submission supplies any tactic syntax. -/
open Lean Meta Elab Command
namespace AdaptRules

private def declareRule (n : Name) (levels : List Name) (t v : Expr) : MetaM Unit := do
  addDecl (.thmDecl {name := n, levelParams := levels, type := t, value := v})

-- Expose local operations to match expressions that do not use their names.
private def expose (ns : Name) (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let mut term := e
  for _ in [:2] do
    term := term.replace fun v => Id.run do
      let .const c ls := v.getAppFn | return none
      if c.getRoot != ns then return none
      let some (.defnInfo d) := env.find? c | return none
      if d.safety != .safe then return none
      let b := d.value.instantiateLevelParams d.levelParams ls
      return some (mkAppN b v.getAppArgs).headBeta
  return term

private def shape (p : Expr) : String :=
  if p.isAppOf `Eq then "equality"
  else if p.isAppOf `Iff then "iff"
  else if p.isAppOf `And then "conjunction"
  else if p.isAppOf `Exists then "existence"
  else if p.isAppOf `Not then "exclusion"
  else if p.isAppOf `LE.le || p.isAppOf `LT.lt || p.isAppOf `GE.ge || p.isAppOf `GT.gt then "bound"
  else "proposition"

-- Keep all binder dependencies and hypotheses when splitting facts.
private partial def project (v : Expr) (depth : Nat) : MetaM (Array Expr) := do
  if depth == 0 then return #[]
  let t ← inferType v
  if t.isAppOfArity ``And 2 then
    let left ← mkAppM ``And.left #[v]
    let right ← mkAppM ``And.right #[v]
    return #[left, right] ++ (← project left (depth-1)) ++ (← project right (depth-1))
  if t.isAppOfArity ``Iff 2 then
    return #[← mkAppM ``Iff.mp #[v], ← mkAppM ``Iff.mpr #[v]]
  if t.isAppOfArity ``Exists 2 then
    let fact ← mkAppM ``Classical.choose_spec #[v]
    return #[fact] ++ (← project fact (depth-1))
  if t.isAppOfArity ``Not 1 then
    let pos := t.appArg!
    if pos.isAppOfArity ``Exists 2 then
      let item ← withLocalDeclD `w pos.getAppArgs[0]! fun w => do
        withLocalDeclD `hw (mkApp pos.appArg! w).headBeta fun hw => do
          let ex ← mkAppOptM ``Exists.intro #[some pos.getAppArgs[0]!, some pos.appArg!, some w, some hw]
          mkLambdaFVars #[w,hw] (mkApp v ex)
      return #[item]
  return #[]

-- Replace a fixed operation everywhere by an arbitrary parameter only
-- when the full original proof still typechecks with no extra equation.
private def abstractOne (src : ConstantInfo) (target chosen : Name) : MetaM (Option Name) := do
  let some proof := src.value? | return none
  let env ← getEnv
  for c in src.type.getUsedConstants do
    if c.getRoot != src.name.getRoot || c != chosen then continue
    let some (.defnInfo d) := env.find? c | continue
    if !d.levelParams.isEmpty || d.safety != .safe || (← isProp d.type) then continue
    let decl ← withLocalDeclD `operation d.type fun f => do
      let repl := fun (e : Expr) => e.replace fun a =>
        if a.isConstOf c then some f else none
      let ty ← mkForallFVars #[f] (repl src.type)
      let pr ← mkLambdaFVars #[f] (repl proof)
      pure (Declaration.thmDecl {name := target, levelParams := src.levelParams, type := ty, value := pr})
    if let .ok _ := env.addDecl decl then
      addDecl decl
      return some c
  return none

private def derive (old stem chosen : Name) : MetaM Unit := do
  let src ← getConstInfo old
  let proof ← mkConstWithLevelParams old
  if !(← isProp src.type) then throwError "Not a proposition {old}"
  let normal ← expose old.getRoot src.type
  declareRule stem src.levelParams normal proof
  let (arity, kind, projections) ← forallTelescope src.type fun xs body => do
    let facts ← project (mkAppN proof xs) 3
    let result ← facts.mapM fun f => mkLambdaFVars xs f
    pure (xs.size,shape body,result)
  for i in [:projections.size] do
    let p := projections[i]!
    let t ← inferType p
    let name := stem.appendAfter ("Part" ++ toString (i+1))
    declareRule name src.levelParams (← expose old.getRoot t) p
  let replaced ← if chosen.isAnonymous then pure none else abstractOne src (stem.appendAfter "Free") chosen
  logInfo m!"R30RULE {old} {stem} {arity} {kind} {projections.size} {replaced.getD Name.anonymous}"

elab "adapt_proof " old:ident " as " fresh:ident : command => do
  liftTermElabM <| derive old.getId fresh.getId .anonymous
elab "generalize_proof " old:ident " as " fresh:ident " varying " chosen:ident : command => do
  liftTermElabM <| derive old.getId fresh.getId chosen.getId

-- Record dependencies in the proof, independently of tactics attempted.
elab "report_rules " n:ident : command => do
  let c ← getConstInfo n.getId
  let some v := c.value? | throwError "Missing proof body"
  let env ← getEnv
  let mut used := #[]
  let mut pending := v.getUsedConstants
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let x := pending[pending.size - 1]!
    pending := pending.pop
    if seen.contains x then continue
    seen := seen.insert x
    if x.toString.startsWith "Rule30" then
      used := used.push x
    else if (env.getModuleIdxFor? x).isNone then
      if let some info := env.find? x then
        if let some val := info.value? then
          pending := pending ++ val.getUsedConstants
  logInfo m!"R30USED {n.getId} {String.intercalate "," (used.toList.map toString)}"
-- Audit a balanced conjunction of the actual statements with the actual
-- proofs. This avoids walking the same imported mathlib graph for every
-- projection. Every leaf is a checked, non-erased theorem reference.
private partial def bundle (xs : Array Expr) : MetaM Expr := do
  if xs.size == 1 then return xs[0]!
  let cut := xs.size / 2
  let a ← bundle (xs.extract 0 cut)
  let b ← bundle (xs.extract cut xs.size)
  mkAppM ``And.intro #[a,b]

elab "seal_rules " output:ident " using " ids:ident,+ : command => do
  let members := ids.getElems.map Syntax.getId
  liftTermElabM do
    let mut levels : List Name := []
    let mut proofs := #[]
    for k in members do
      let info ← getConstInfo k
      for u in info.levelParams do
        if !levels.contains u then levels := u :: levels
      proofs := proofs.push (← mkConstWithLevelParams k)
    let certificate ← bundle proofs
    let type ← inferType certificate
    declareRule output.getId levels type certificate
    logInfo m!"R30SEALED {proofs.size}"


end AdaptRules
