import Lean

/-!
Elaborate a single mathematical field in the surrounding binder context.
The caller is responsible for restricting identifiers and symbols to the current
model's vocabulary *before* encoding the field as a string. This second check
limits the grammar, even when extra syntax is installed by an imported module.
It does not interpret commands, invoke a tactic parser or execute input.
-/

namespace Ortopia.MathField
open Lean Elab Term

private def names (entries : List String) : NameSet :=
  entries.foldl (fun acc s => acc.insert ((s.splitOn ".").foldl Name.str .anonymous)) {}

-- Parser node names in Lean and mathlib 4.8. Only these built-in mathematical
-- forms may be elaborated. No generic extension, quotation or tactic nodes.
private def permitted : NameSet := names [
  "null", "group", "num", "scientific", "fieldIdx",
  "Lean.Parser.Term.fun", "Lean.Parser.Term.basicFun", "Lean.Parser.Term.forall",
  "Lean.Parser.Term.explicitBinder", "Lean.Parser.Term.typeSpec",
  "Lean.Parser.Term.let", "Lean.Parser.Term.letDecl", "Lean.Parser.Term.letIdDecl",
  "Lean.Parser.Term.app", "Lean.Parser.Term.explicit", "Lean.Parser.Term.proj",
  "Lean.Parser.Term.typeAscription",
  "Lean.Parser.Term.arrow", "Lean.Parser.Term.prop", "Lean.Parser.Term.paren",
  "Lean.Parser.Term.tuple", "Lean.Parser.Term.anonymousCtor", "Lean.Parser.Term.dotIdent",
  "Lean.Parser.Term.match", "Lean.Parser.Term.matchDiscr", "Lean.Parser.Term.matchAlts",
  "Lean.Parser.Term.matchAlt", "Lean.Parser.Term.hole",
  "Lean.binderIdent", "Lean.explicitBinders", "Lean.bracketedExplicitBinders",
  "Lean.unbracketedExplicitBinders", "Batteries.ExtendedBinder.extBinders",
  "Batteries.ExtendedBinder.extBinder", "Lean.term∃__,_", "Lean.term∀__,_",
  "Lean.binderTerm∈_", "Lean.binderTerm∉_", "Lean.binderTerm≠_", "Lean.binderTerm<_",
  "Lean.binderTerm≤_", "Lean.binderTerm>_", "Lean.binderTerm≥_", "term∃_,_",
  "Mathlib.Notation.term∃!_,_", "termIfThenElse", "termDepIfThenElse",
  "term_∧_", "term_∨_", "term_↔_", "term¬_", "term_&&_", "term_||_", "term!_",
  "term_=_", "term_≠_", "term_≤_", "term_≥_", "term_<_", "term_>_", "term_×_",
  "term_+_", "term_-_", "term-_", "term_*_", "term_/_", "term_^_", "term_%_",
  "term_•_", "term|___|", "term⊤", "term⊥", "term_⊓_", "term_⊔_", "term∅",
  "term_∈_", "term_∉_", "term_⊆_", "term_⊂_", "term_∪_", "term_∩_", "Set.term{_|_}",
  "term{_}", "term__[_]", "term[_]", "term_::_", "termℕ", "termℤ", "termℚ", "termℝ",
  "coeNotation", "BigOperators.bigsum", "BigOperators.bigprod",
  "BigOperators.bigOpBinders", "BigOperators.bigOpBinder", "term∑'_,_",
  "term⨆_,_", "term⨅_,_", "MeasureTheory.term∀ᵐ_∂_,_", "MeasureTheory.term∫_,_∂_",
  "MeasureTheory.term∫_,_", "MeasureTheory.term∫_In_,_∂_", "MeasureTheory.term∫_In_,_"
]

private def reserved : NameSet := names [
  "sorry", "sorryAx", "admit", "axiom", "unsafe", "implemented_by", "by",
  "tactic", "native_decide", "run_cmd", "run_meta", "syntax", "macro", "elab",
  "command", "declaration", "def", "theorem", "opaque", "import", "include",
  "IO", "EIO", "BaseIO", "System", "Lean", "ST", "unsafeCast", "extern",
  "dbgTrace", "dbgTraceIfShared", "panic", "panicWithPos", "unreachable"
]

private partial def inspectTree (stx : Syntax) : TermElabM Unit := do
  match stx with
  | .missing => throwError "incomplete mathematical field"
  | .atom .. => pure ()
  | .ident _ _ id prior =>
    if !prior.isEmpty || id.hasMacroScopes || id.isInternal ||
        id.components.any (fun n => reserved.contains n) then
      throwError "disallowed identifier in mathematical field: {id}"
  | .node _ kind children =>
    unless permitted.contains kind do
      throwError "unsupported syntax in mathematical field: {kind}"
    for child in children do inspectTree child

syntax (name := fieldTerm) "ortopiaField% " str : term

@[term_elab fieldTerm] def elaborateField : TermElab := fun stx expectedType? => do
  let some text := stx[1].isStrLit? | throwError "expected a literal mathematical field"
  -- Primed binders and infinite sums use apostrophes. Character and string
  -- literals are outside the allowed syntax tree. Preserve mathematical layout.
  if text.isEmpty || text.utf8ByteSize > 128000 ||
      text.any (fun c => (c.toNat < 32 && ![9, 10, 13].contains c.toNat) ||
        (127 ≤ c.toNat && c.toNat ≤ 159) ||
        [34, 35, 36, 92, 96, 171, 187, 8232, 8233].contains c.toNat) ||
      ["--", "/-", "-/"].any (fun s => (text.splitOn s).length > 1) then
    throwError "invalid character, comment or length in mathematical field"
  -- The Lean 4.8 lexer rejects tabs. Use one fixed indentation convention.
  let source := text.replace "\t" "    "
  let .ok expr := Parser.runParserCategory (← getEnv) `term source "<math field>"
    | throwError "expected exactly one mathematical expression"
  inspectTree expr
  let e ← withoutErrToSorry <| elabTermEnsuringType expr expectedType?
  if e.hasSorry then throwError "incomplete mathematical field"
  return e

end Ortopia.MathField
