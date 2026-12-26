/- A numeric input fixes ordinary arithmetic, never a free dictionary of
   uninterpreted operations. Keep every legal dimension and all public plans.
   No boundedness, existence of an optimizer or positivity of data is assumed. -/
namespace Real36
open ModelJudge
variable {I P : Type} {a b : Model I P ℝ}

def preferred (s : Sense) (u v : ℝ) : Prop :=
  match s with
  | .min => u ≤ v
  | .max => v ≤ u

def optimal (m : Model I P ℝ) (d : I) (x : P) (v : ℝ) : Prop :=
  PlanGraph.Reachable m d x v ∧
  ∀ y w, PlanGraph.Reachable m d y w → preferred m.sense v w

def Complete (gold candidate : Model I P ℝ) : Prop :=
  PlanGraph.Obligations gold candidate ∧
  ∀ d, gold.accepts d → ∀ x v, optimal gold d x v ↔ optimal candidate d x v

theorem completeOfGraph (h : PlanGraph.Equivalent a b) : Complete a b := by
  refine ⟨PlanGraph.obligations_iff_equivalent.mpr h, ?_⟩
  intro d hd x v
  have both := h.2 d hd
  constructor
  · rintro ⟨hx, win⟩
    refine ⟨(both x v).mp hx, ?_⟩
    intro y w hy
    rw [← h.1]
    exact win y w ((both y w).mpr hy)
  · rintro ⟨hx, win⟩
    refine ⟨(both x v).mpr hx, ?_⟩
    intro y w hy
    rw [h.1]
    exact win y w ((both y w).mp hy)

/-- Instantiating the scalar operations leaves integral cargo decisions integral. -/
theorem naturalDomain (v : ℝ) :
    Pilot.natValue v ↔ ∃ n : Nat, v = (n : ℝ) := by
  have units (n : Nat) : Pilot.sum n (fun _ => (1 : ℝ)) = (n : ℝ) := by
    induction n with
    | zero => exact (Nat.cast_zero).symm
    | succ n ih =>
      change Pilot.sum n (fun _ => (1 : ℝ)) + 1 = ((n + 1 : Nat) : ℝ)
      rw [ih, Nat.cast_succ]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.trans (units n)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.trans (units n).symm⟩

theorem allModels (DIMS : Nat) :
    let p := parameter ℝ DIMS
    Complete (asModel p (Reference.model p)) (asModel p (Candidate.model p)) :=
  completeOfGraph (effective DIMS)

end Real36
#print axioms Real36.completeOfGraph
#print axioms Real36.naturalDomain
#print axioms Real36.allModels
