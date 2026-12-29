import ModelJudge

/-!
The reference alone specifies the mathematical hypotheses. At each such input
compare the joint graph of the public decision and its exact objective value.
Raw decision types and the number of private lifts may differ.
-/
namespace PlanGraph
set_option autoImplicit false
open ModelJudge

variable {I P V : Type}

def Reachable (m : Model I P V) (d : I) (plan : P) (value : V) : Prop :=
  ∃ x : m.Raw d, m.feasible d x ∧ m.observe d x = plan ∧ m.value d x = value

def Equivalent (gold submitted : Model I P V) : Prop :=
  gold.sense = submitted.sense ∧
  ∀ d, gold.accepts d → ∀ plan value,
    Reachable gold d plan value ↔ Reachable submitted d plan value

def TransfersOn (scope : I → Prop) (a b : Model I P V) : Prop :=
  ∀ d, scope d → ∀ x : a.Raw d, a.feasible d x →
    Reachable b d (a.observe d x) (a.value d x)

variable {a b : Model I P V}

theorem equivalentOfTransfers (sense : a.sense = b.sense)
    (forward : TransfersOn a.accepts a b)
    (backward : TransfersOn a.accepts b a) : Equivalent a b := by
  refine ⟨sense, ?_⟩
  intro d hd plan value
  constructor
  · rintro ⟨x, hx, hp, hv⟩
    obtain ⟨y, hy, hp', hv'⟩ := forward d hd x hx
    exact ⟨y, hy, hp'.trans hp, hv'.trans hv⟩
  · rintro ⟨y, hy, hp, hv⟩
    obtain ⟨x, hx, hp', hv'⟩ := backward d hd y hy
    exact ⟨x, hx, hp'.trans hp, hv'.trans hv⟩

theorem refOnly (d : I) (x : a.Raw d) (hd : a.accepts d) (hx : a.feasible d x)
    (hn : ¬ Reachable b d (a.observe d x) (a.value d x)) : ¬ Equivalent a b :=
  fun h => hn ((h.2 d hd _ _).mp ⟨x, hx, rfl, rfl⟩)

theorem candOnly (d : I) (x : b.Raw d) (hd : a.accepts d) (hx : b.feasible d x)
    (hn : ¬ Reachable a d (b.observe d x) (b.value d x)) : ¬ Equivalent a b :=
  fun h => hn ((h.2 d hd _ _).mpr ⟨x, hx, rfl, rfl⟩)

/-- Changing the submitted input predicate has no effect on this criterion. -/
theorem ignoresSubmittedDomain (a b : Model I P V) (scope : I → Prop) :
    Equivalent a { b with accepts := scope } ↔ Equivalent a b := by
  rfl

/-- Both directions use the hypotheses of the reference, even when the
candidate has a different input predicate or different auxiliary variables. -/
structure Obligations (gold submitted : Model I P V) : Prop where
  sense : gold.sense = submitted.sense
  forward : TransfersOn gold.accepts gold submitted
  backward : TransfersOn gold.accepts submitted gold

theorem transferOfMap {scope : I → Prop}
    (transform : (d : I) → scope d → (x : a.Raw d) → a.feasible d x → b.Raw d)
    (preserves : ∀ d hd x hx,
      let y := transform d hd x hx
      b.feasible d y ∧ b.observe d y = a.observe d x ∧ b.value d y = a.value d x) :
    TransfersOn scope a b :=
  fun d hd x hx => ⟨transform d hd x hx, preserves d hd x hx⟩

theorem Obligations.equivalent (h : Obligations a b) : Equivalent a b :=
  equivalentOfTransfers h.sense h.forward h.backward

theorem obligations_iff_equivalent : Obligations a b ↔ Equivalent a b := by
  refine ⟨Obligations.equivalent, ?_⟩
  intro h
  refine ⟨h.1, ?_, ?_⟩
  · intro d hd x hx
    exact (h.2 d hd (a.observe d x) (a.value d x)).mp ⟨x, hx, rfl, rfl⟩
  · intro d hd y hy
    exact (h.2 d hd (b.observe d y) (b.value d y)).mpr ⟨y, hy, rfl, rfl⟩

namespace Strict

/-- The two witnesses must match the *same* public decision and exact value.
The decision map is the one already compiled into the model. Neither the
reference domain nor a submitted output is repaired by the scorer. -/
def AllFeasible (gold submission : Model I P V) : Prop :=
  gold.sense = submission.sense ∧
  TransfersOn gold.accepts gold submission ∧
  TransfersOn gold.accepts submission gold

/-- Existing proofs of the joint graph are reusable without reinterpreting
any input, observation, or value. This includes every nonoptimal witness. -/
theorem allFeasible_iff : AllFeasible a b ↔ Equivalent a b := by
  constructor
  · exact fun h => equivalentOfTransfers h.1 h.2.1 h.2.2
  · intro h
    have o := obligations_iff_equivalent.mpr h
    exact ⟨o.sense, o.forward, o.backward⟩

theorem refuted_iff : (¬ AllFeasible a b) ↔ (¬ Equivalent a b) :=
  not_congr allFeasible_iff

/-- A single missing pair in either direction is decisive, even when the
two models share all optimal decisions and the same objective range. -/
theorem missingPair (d : I) (hd : a.accepts d) (p : P) (v : V)
    (bad : ¬ (Reachable a d p v ↔ Reachable b d p v)) : ¬ AllFeasible a b :=
  fun h => bad ((allFeasible_iff.mp h).2 d hd p v)

end Strict

theorem equivalentSelf (m : Model I P V) : Equivalent m m :=
  ⟨rfl, fun _ _ _ _ => Iff.rfl⟩

/-- A change in objective direction alone excludes equivalence. -/
theorem differentSense (h : a.sense ≠ b.sense) : ¬ Equivalent a b :=
  fun equivalent => h equivalent.1

namespace Conditional

variable {Rule S : Type} {D B R : S → Type}

abbrev Family (S : Type) (D B R : S → Type) :=
  (p : S) → Model (D p) (B p) (R p)

def Fits (gold : Rule → Family S D B R) (candidate : Family S D B R) (r : Rule) : Prop :=
  ∀ p, Obligations (gold r p) (candidate p)

inductive Evidence (gold : Rule → Family S D B R) (candidate : Family S D B R) : Type where
  | all (proof : ∀ r, Fits gold candidate r)
  | none (refutations : ∀ r, ¬ Fits gold candidate r)
  | depends (r s : Rule) (positive : Fits gold candidate r) (negative : ¬ Fits gold candidate s)

theorem fits_iff (gold : Rule → Family S D B R) (candidate : Family S D B R) (r : Rule) :
    Fits gold candidate r ↔ ∀ p, Equivalent (gold r p) (candidate p) :=
  ⟨fun h p => (h p).equivalent, fun h p => obligations_iff_equivalent.mpr (h p)⟩

theorem depends_excludes_uniform (gold : Rule → Family S D B R) (candidate : Family S D B R)
    {r s : Rule} (a : Fits gold candidate r) (b : ¬ Fits gold candidate s) :
    (¬ ∀ v, Fits gold candidate v) ∧ (¬ ∀ v, ¬ Fits gold candidate v) :=
  ⟨fun h => b (h s), fun h => h r a⟩

end Conditional

end PlanGraph
