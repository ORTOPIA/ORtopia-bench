import Proof
set_option autoImplicit false
namespace Exact537
open WholeReference
variable {p : Parameter}
abbrev Point (p : Parameter) := Fin p.nDim → ℝ
abbrev Log (p : Parameter) := List (Point p × ℝ)

/-- Successive calls are synchronous, valued by one fixed response, with
    exactly q observations debited for any non-stopping step. A policy
    is a function of the already observed log and balance only. -/
structure Rule (p : Parameter) (q : Nat) where
  request : Log p → Nat → Option (Fin q → Point p)
  recommend : Log p → Nat → Point p

def startup (d : Input p) : Log p :=
  List.ofFn (fun i => (d.observed i, d.measured i))

inductive Run (d : Input p) (s : Rule p d.batchSize) :
    Log p → Nat → Point p → Prop
  | stop (l : Log p) (b : Nat) (h : s.request l b = none)
    (ok : d.inDomain (s.recommend l b)) :
    Run d s l b (s.recommend l b)
  | batch (l : Log p) (b : Nat) (z : Fin d.batchSize → Point p) (x : Point p)
    (h : s.request l b = some z) (room : d.batchSize ≤ b)
    (valid : ∀ i, d.inDomain (z i))
    (next : Run d s (l ++ List.ofFn (fun i => (z i,d.response (z i)))) (b-d.batchSize) x) :
    Run d s l b x

theorem legal (d : Input p) (s : Rule p d.batchSize) (l : Log p) (b : Nat)
    (x : Point p) (r : Run d s l b x) : d.inDomain x := by
  induction r with
  | stop _ _ _ ok => exact ok
  | batch _ _ _ _ _ _ _ _ ih => exact ih

theorem result (d : Input p) (x : Plan p) :
    ((∃ s, Run d s (startup d) d.budget x.design) ↔ (submitted p).feasible d x) ∧
    ((model p).feasible d x ↔ (submitted p).feasible d x) ∧
    (model p).value d x = (submitted p).value d x ∧
    (submitted p).value d x = d.response x.design := by
  refine ⟨?_, Iff.rfl, rfl, rfl⟩
  constructor
  · rintro ⟨s,r⟩
    exact legal d s _ _ _ r
  · intro hx
    let s : Rule p d.batchSize := ⟨fun _ _ => none, fun _ _ => x.design⟩
    exact ⟨s, Run.stop (d := d) (s := s) (startup d) d.budget rfl hx⟩
end Exact537
#check Exact537.legal
#print axioms Exact537.legal
#check Exact537.result
#print axioms Exact537.result
