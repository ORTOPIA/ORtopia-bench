import PlanGraph

/- The problem author fixes the legal input, the business observation and
   objective convention before judging any entry. The candidate's input
   predicate never narrows this domain. All maps here are evaluator data.
   Require the original objective direction and value on the same decision.
   An adapter cannot rewrite the cost or filter a solution. -/
namespace BusinessDecision
open ModelJudge PlanGraph
set_option autoImplicit false

variable {I J P Q V : Type}

structure Adapter (I J P Q : Type) where
  encode : I → J
  read : I → Q → P

def decoded (b : Model J Q V) (e : Adapter I J P Q) : Model I P V where
  Raw := fun i => b.Raw (e.encode i)
  accepts := fun i => b.accepts (e.encode i)
  feasible := fun i => b.feasible (e.encode i)
  observe := fun i x => e.read i (b.observe (e.encode i) x)
  value := fun i => b.value (e.encode i)
  sense := b.sense

def Effective (a : Model I P V) (b : Model J Q V) (e : Adapter I J P Q) : Prop :=
  Strict.AllFeasible a (decoded b e)

variable {a : Model I P V} {b : Model J Q V} {e : Adapter I J P Q}

theorem all_pairs : Effective a b e ↔
    a.sense = b.sense ∧ ∀ i, a.accepts i → ∀ plan value,
    Reachable a i plan value ↔
      ∃ y : b.Raw (e.encode i), b.feasible (e.encode i) y ∧
        e.read i (b.observe (e.encode i) y) = plan ∧ b.value (e.encode i) y = value :=
  Strict.allFeasible_iff

theorem identity (a b : Model I P V) :
    Effective a b ⟨id, fun _ => id⟩ ↔ PlanGraph.Equivalent a b :=
  Strict.allFeasible_iff

theorem sourceOnly (i : I) (hi : a.accepts i) (x : a.Raw i) (hx : a.feasible i x)
    (absent : ¬ Reachable (decoded b e) i (a.observe i x) (a.value i x)) :
    ¬ Effective a b e :=
  fun h => refOnly i x hi hx absent (Strict.allFeasible_iff.mp h)

theorem candidateOnly (i : I) (hi : a.accepts i) (y : b.Raw (e.encode i))
    (hy : b.feasible (e.encode i) y)
    (absent : ¬ Reachable a i (e.read i (b.observe (e.encode i) y)) (b.value (e.encode i) y)) :
    ¬ Effective a b e :=
  fun h => candOnly (b := decoded b e) i y hi hy absent (Strict.allFeasible_iff.mp h)

/-- Sufficient bounds are part of the original problem only when specified.
    A domain proof may be instantiated only if the original inputs imply it. -/
theorem on_source (scope : I → Prop)
    (covers : ∀ i, a.accepts i → scope i)
    (cert : Effective {a with accepts := scope} b e) : Effective a b e := by
  obtain ⟨sense, pairs⟩ := all_pairs.mp cert
  exact all_pairs.mpr ⟨sense, fun i hi => pairs i (covers i hi)⟩

/-- A finite M row may be inserted or removed only after proving it
    redundant on *every* otherwise feasible plan of the source. Checking
    the fastest schedule or a single optimal solution is insufficient. -/
def addRows (m : Model I P V) (row : ∀ i, m.Raw i → Prop) : Model I P V :=
  {m with feasible := fun i x => m.feasible i x ∧ row i x}

theorem validRelaxation (row : ∀ i, a.Raw i → Prop)
    (valid : ∀ i, a.accepts i → ∀ x, a.feasible i x → row i x) :
    Effective (addRows a row) b e ↔ Effective a b e := by
  have same : ∀ i, a.accepts i → ∀ plan value,
      Reachable (addRows a row) i plan value ↔ Reachable a i plan value := by
    intro i hi p v
    constructor
    · rintro ⟨x, hx, hp, hv⟩
      exact ⟨x,hx.1,hp,hv⟩
    · rintro ⟨x,hx,hp,hv⟩
      exact ⟨x,⟨hx,valid i hi x hx⟩,hp,hv⟩
  constructor
  · intro cert
    obtain ⟨hs,h⟩ := all_pairs.mp cert
    apply all_pairs.mpr
    exact ⟨hs,fun i hi p v => (same i hi p v).symm.trans (h i hi p v)⟩
  · intro cert
    obtain ⟨hs,h⟩ := all_pairs.mp cert
    apply all_pairs.mpr
    exact ⟨hs,fun i hi p v => (same i hi p v).trans (h i hi p v)⟩

inductive ProofKind where
  | exactGraph | decodedGraph | statedDomain | pairCounterexample | incomplete
  deriving DecidableEq, Repr

inductive Verdict where
  | pass | fail | undetermined
  deriving DecidableEq, Repr

def decideBusiness (k : ProofKind) (pending : Bool) : Verdict :=
  match k with
  | .pairCounterexample => .fail
  | .incomplete => .undetermined
  | _ => if pending then .undetermined else .pass

def Checked (a : Model I P V) (b : Model J Q V) (e : Adapter I J P Q) : ProofKind → Prop
  | .pairCounterexample => ¬ Effective a b e
  | .incomplete => True
  | _ => Effective a b e

theorem sound {k : ProofKind} {pending : Bool} (h : Checked a b e k)
    (yes : decideBusiness k pending = .pass) : Effective a b e ∧ pending = false := by
  cases k <;> cases pending <;> first | exact ⟨h, rfl⟩ | contradiction

theorem refutation {k : ProofKind} {pending : Bool} (h : Checked a b e k)
    (no : decideBusiness k pending = .fail) : ¬ Effective a b e := by
  cases k <;> cases pending <;> first | exact h | contradiction

def line (s : String) : Option String := do
  let [pid, route, extra] := s.splitOn " " | none
  let k ← match route with
    | "exact" => some ProofKind.exactGraph
    | "decoded" => some ProofKind.decodedGraph
    | "source" => some ProofKind.statedDomain
    | "counterexample" => some ProofKind.pairCounterexample
    | "incomplete" => some ProofKind.incomplete
    | _ => none
  guard (extra == "clear" || extra == "pending")
  let label := match decideBusiness k (extra == "pending") with
    | .pass => "pass"
    | .fail => "fail"
    | .undetermined => "undetermined"
  return pid ++ " " ++ label
end BusinessDecision

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    match BusinessDecision.line row.trim with
    | some result => IO.println result
    | none => throw (IO.userError "unrecognized evidence")

