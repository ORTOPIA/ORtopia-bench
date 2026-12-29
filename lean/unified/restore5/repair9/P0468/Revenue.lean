import JointInput

/-!
P0468: evaluate a supplied routing realization under the joint process.
This checks physical service traces. The algorithm-specific routing rule,
its nonanticipation and its optimality are separate obligations.
-/
namespace LearningQueues.JointInput.Revenue

open MeasureTheory Filter Classical
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

variable {p : Parameter} {d : Input p} {Ω : Type} [MeasurableSpace Ω]

/-- Server, zero-based service index at that server and actual start time. -/
structure Start (p : Parameter) where
  server : I p
  slot : ℕ
  time : ℝ

/-- Each (customer type, arrival index) can start at most once.
Waiting customers have no service record until their actual start. -/
abbrev Dispatch (p : Parameter) (Ω : Type) := I p → ℕ → Ω → Option (Start p)

def finish (x : Process d Ω) (ω : Ω) (z : Start p) : ℝ :=
  z.time + x.duration z.server z.slot ω

/-- No pre-arrival start, duplicate service slot, skipped predecessor
or overlap on a server. The network here is fully compatible. -/
def physical (x : Process d Ω) (a : Dispatch p Ω) : Prop :=
  ∀ᵐ ω ∂x.law, ∀ i n z, a i n ω = some z →
    x.arrival i n ω ≤ z.time ∧
    (∀ i' n' z', a i' n' ω = some z' → z'.server = z.server →
      z'.slot = z.slot → i' = i ∧ n' = n) ∧
    (∀ k : ℕ, z.slot = k+1 → ∃ i' n' z', a i' n' ω = some z' ∧
      z'.server = z.server ∧ z'.slot = k ∧ finish x ω z' ≤ z.time)

def completed (x : Process d Ω) (a : Dispatch p Ω) (i j : I p)
    (n : ℕ) (t : ℝ) (ω : Ω) : Prop :=
  ∃ z, a i n ω = some z ∧ z.server = j ∧ 0 ≤ finish x ω z ∧ finish x ω z ≤ t

def count (x : Process d Ω) (a : Dispatch p Ω) (i j : I p) (t : ℝ) (ω : Ω) : ℕ :=
  ((Finset.range (x.count i t ω)).filter (fun n => completed x a i j n t ω)).card

theorem count_le (x : Process d Ω) (a : Dispatch p Ω) (i j : I p) (t : ℝ) (ω : Ω) :
    count x a i j t ω ≤ x.count i t ω := by
  unfold count
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_range _).le

theorem initially_empty (x : Process d Ω) (a : Dispatch p Ω) (i j : I p) :
    ∀ᵐ ω ∂x.law, count x a i j 0 ω = 0 := by
  filter_upwards [x.paths] with ω hw
  exact Nat.eq_zero_of_le_zero ((count_le x a i j 0 ω).trans (hw i).1.le)

/-- Integrability guards against a spurious default integral of zero. -/
structure Run (x : Process d Ω) where
  dispatch : Dispatch p Ω
  legal : physical x dispatch
  integrable : ∀ i j t, 0 ≤ t →
    Integrable (fun ω => (count x dispatch i j t ω : ℝ)) x.law

variable {x : Process d Ω}

def expected (r : Run x) (i j : I p) (t : ℝ) : ℝ :=
  ∫ ω, (count x r.dispatch i j t ω : ℝ) ∂x.law

def cumulative (r : Run x) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, d.trueMean i j * expected r i j t

def rate (r : Run x) (t : ℝ) : Option ℝ :=
  if 0 < t then some (cumulative r t / t) else none

/-- Evaluation at positive times only. Values outside that domain are
irrelevant to a limit at plus infinity. -/
def longRun (r : Run x) (v : ℝ) : Prop :=
  Tendsto (fun t => cumulative r t / t) atTop (𝓝 v)

def stable (r : Run x) : Prop :=
  ∀ i, ∃ b : ℝ, Tendsto (fun t => d.arrival i * t - ∑ j, expected r i j t) atTop (𝓝 b)

def workload (r : Run x) : Prop :=
  ∀ j t, 0 ≤ t → (∑ i, expected r i j t) ≤ t * (d.service j - d.epsilon)

def lineLimits (r : Run x) (f : Flow p) : Prop :=
  ∀ i j, Tendsto (fun t => expected r i j t / t) atTop (𝓝 (f i j))

end
end LearningQueues.JointInput.Revenue
