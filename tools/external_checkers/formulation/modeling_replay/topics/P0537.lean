import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Tactic.NormNum
namespace Search
open MeasureTheory ProbabilityTheory
-- Single feasible coordinate x=0, zero function, unit budget and batch,
-- zero GP (a valid degenerate constant prior), empty evaluations.
def feasible (xs : List ℝ) := xs.Nodup ∧ ∀ x ∈ xs, x = 0
theorem emptyHistoryWitness :
    feasible [] ∧ (∃ x : ℝ, x = 0 ∧ (fun _ : ℝ => (0 : ℝ)) x = 0) ∧
    ¬(1 ≤ ([] : List ℝ).length) := by
  simp [feasible]
#print axioms emptyHistoryWitness
-- On a singleton design domain a GP with mean zero and variance one amounts
-- to one standard normal coordinate. Its realized deterministic minimum is w.
-- Every ex-ante expected score for a fixed policy is one scalar. No such
-- scalar agrees a.s. with the realized minimum, irrespective of query timing.
theorem fixedDesignBayesScore (score : ℝ) :
    ∀ᵐ w : ℝ ∂gaussianReal 0 1, (fun _ : Unit => w) () ≠ score := by
  rw [ae_iff]
  change gaussianReal 0 1 {w : ℝ | ¬ w ≠ score} = 0
  have hs : {w : ℝ | ¬ w ≠ score} = {score} := by ext w; simp
  rw [hs,gaussianReal,if_neg one_ne_zero,withDensity_apply _ (MeasurableSet.singleton score)]
  simp
#print axioms fixedDesignBayesScore
end Search

noncomputable section
namespace TerminalDesign
variable {X : Type} [DecidableEq X] {q : ℕ}
abbrev History (X : Type) := List (X × ℝ)
abbrev Batch (X : Type) (q : ℕ) := Fin q → X

def insertFirst (h : History X) (entry : X × ℝ) : History X :=
  if entry.1 ∈ h.map Prod.fst then h else h ++ [entry]
def observe (f : X → ℝ) (h : History X) (batch : Batch X q) : History X :=
  (List.ofFn (fun i => (batch i,f (batch i)))).foldl insertFirst h

-- A query chosen before seeing any current-batch values. A seed may be
-- included in the policy; its type and value are the same across realizations.
structure Policy (X Seed : Type) (q : ℕ) where
  next : Seed → History X → ℕ → Option (Batch X q)
  recommend : Seed → History X → ℕ → X
def halt {Seed : Type} (x : X) : Policy X Seed q :=
  ⟨fun _ _ _ => none,fun _ _ _ => x⟩

-- A transcript carries the exact raw budget after every evaluation, including
-- its remainder mod q. A conditional acquisition rule applies only to queries.
inductive Run {Seed : Type} (f : X → ℝ) (policy : Policy X Seed q)
    (seed : Seed) (allowed : History X → Batch X q → Prop) :
    ℕ → History X → ℕ → X → Prop where
  | stop {b h} : policy.next seed h b = none →
      Run f policy seed allowed b h 0 (policy.recommend seed h b)
  | step {b h n x batch} : 0 < q → q ≤ b → policy.next seed h b = some batch →
      allowed h batch →
      Run f policy seed allowed (b-q) (observe f h batch) n x →
      Run f policy seed allowed b h (n+1) x
theorem budget {Seed : Type} {f : X → ℝ} {pi : Policy X Seed q} {seed : Seed}
    {test : History X → Batch X q → Prop} {b h n x}
    (r : Run f pi seed test b h n x) : n*q ≤ b := by
  induction r with
  | stop => simp
  | step hq hle _ _ _ ih => rw [Nat.add_mul,one_mul]; omega

theorem uniformChoice {Seed : Type} (x : X) :
    ∃ pi : Policy X Seed q, ∀ (seed : Seed) (f : X → ℝ) (h : History X) (b : ℕ)
      (test : History X → Batch X q → Prop), Run f pi seed test b h 0 x :=
  ⟨halt x,fun _ _ _ _ _ => Run.stop rfl⟩

theorem whole {Seed : Type} (seed : Seed) (f : X → ℝ) (h : History X) (b : ℕ)
    (test : History X → Batch X q → Prop) (hq : 0 < q) (x : X) (v : ℝ) :
    f x = v ↔ ∃ (pi : Policy X Seed q) (n : ℕ),
       Run f pi seed test b h n x ∧ n ≤ b / q ∧ f x = v := by
  constructor
  · intro hx
    exact ⟨halt x,0,Run.stop rfl,Nat.zero_le _,hx⟩
  · rintro ⟨_,_,_,_,hv⟩
    exact hv
theorem allRunLengths {Seed : Type} {seed : Seed} {f : X → ℝ} {pi : Policy X Seed q}
    {h : History X} {b n : ℕ} {test : History X → Batch X q → Prop} {x : X}
    (hq : 0 < q) (result : Run f pi seed test b h n x) : n ≤ b / q :=
  (Nat.le_div_iff_mul_le hq).2 (budget result)
#print axioms whole
#print axioms uniformChoice
#print axioms allRunLengths
end TerminalDesign
end

