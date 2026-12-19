import Lean
import ModelJudge

/-! Validate a submitted claim against the published theorem's complete
    telescope. Instantiate the candidate on those exact parameters so
    no stronger input hypothesis can be slipped into the proof. -/
open Lean Meta

def checkReformulation (reference model proof : Name) : MetaM Unit := do
  let refInfo ← getConstInfo reference
  let modelInfo ← getConstInfo model
  let proofInfo ← getConstInfo proof
  forallTelescope refInfo.type fun args goal => do
    unless goal.isAppOfArity ``ModelJudge.Equivalent 5 do
      throwError "unexpected reference claim {reference}"
    let source := goal.getAppArgs[3]!
    let modelType ← mkForallFVars args (← inferType source)
    unless ← isDefEq modelInfo.type modelType do
      throwError "{model} must take the published parameters and return the same kind of model"
    let submitted := mkAppN (mkConst model) args
    let claim ← mkForallFVars args (mkApp goal.appFn! submitted)
    unless ← isDefEq proofInfo.type claim do
      throwError "{proof} must prove equivalence of the published reference and {model} under exactly the published hypotheses"
    -- Have the kernel accept the proof at the expected type too.
    let name ← mkFreshUserName `checkedSubmission
    addDecl (.thmDecl { name, levelParams := [], type := claim, value := mkConst proof })
