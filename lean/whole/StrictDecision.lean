import PlanGraph

/- The evidence tag is supplied by the trusted compiler. This executable
   checks the decision table. It never treats a receipt as a proof term. -/
namespace StrictDecision
open ModelJudge PlanGraph
set_option autoImplicit false

inductive Evidence where
  | proved | refuted | missing
  deriving DecidableEq

inductive Verdict where
  | pass | fail | undetermined
  deriving DecidableEq

def decideGraph (graph : Evidence) (extraRefuted extraUnchecked : Bool) : Verdict :=
  if extraRefuted then .fail
  else match graph with
       | .proved => if extraUnchecked then .undetermined else .pass
       | .refuted => .fail
       | .missing => .undetermined

theorem pass_iff (ev : Evidence) (bad pending : Bool) :
    decideGraph ev bad pending = .pass ↔
      ev = .proved ∧ bad = false ∧ pending = false := by
  cases ev <;> cases bad <;> cases pending <;> decide

variable {I P V : Type} {a b : Model I P V}

def ValidEvidence (a b : Model I P V) : Evidence → Prop
  | .proved => PlanGraph.Equivalent a b
  | .refuted => ¬ PlanGraph.Equivalent a b
  | .missing => True

theorem pass_sound {ev : Evidence} {bad pending : Bool}
    (verified : ValidEvidence a b ev)
    (h : decideGraph ev bad pending = .pass) : Strict.AllFeasible a b := by
  obtain ⟨rfl, _, _⟩ := (pass_iff ev bad pending).mp h
  exact Strict.allFeasible_iff.mpr verified

theorem reject_missing_pair {ev : Evidence} (bad pending : Bool)
    (verified : ValidEvidence a b ev) (i : I) (hi : a.accepts i) (x : P) (v : V)
    (absent : ¬ (Reachable a i x v ↔ Reachable b i x v)) :
    decideGraph ev bad pending ≠ .pass :=
  fun h => Strict.missingPair i hi x v absent (pass_sound verified h)

def line (s : String) : Option String := do
  let [pid, status, strict, extra] := s.splitOn " " | none
  let ev ← match status, strict with
    | "equivalent", "correct" => some Evidence.proved
    | "different", "not-passed" => some Evidence.refuted
    | "unknown", "unknown" => some Evidence.missing
    | _, _ => none
  guard (["clear", "refuted", "unchecked"].contains extra)
  let verdict := decideGraph ev (extra == "refuted") (extra == "unchecked")
  let label := match verdict with
    | .pass => "pass"
    | .fail => "fail"
    | .undetermined => "undetermined"
  return pid ++ " " ++ label
end StrictDecision

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let row ← stdin.getLine
    if row.isEmpty then break
    match StrictDecision.line row.trim with
    | some result => IO.println result
    | none => throw (IO.userError "malformed graph evidence")

