import Workload
import Mathlib.Data.Real.EReal

/-! P0505. Joint plan and objective contract for the finite queue, its
nonpreemptive dispatch reports, the diffusion, and the policy sequence.
The stochastic basis is a parameter because it contains a type. The weak
problem ranges over all such parameters in weakCosts below. -/
namespace WholeReference
set_option autoImplicit false
noncomputable section
open Workload505
open scoped ENNReal

structure Parameter where
  queue : FiniteReference.Parameter
  stochastic : StochasticOps
  rules : PolicyRules queue
  basis : Basis

inductive Request (q : FiniteReference.Parameter) where
  | fixed (system : FiniteReference.Input q)
  | dispatch (system : FiniteReference.Input q)
  | workload (family : Family q) (start : ℝ)
  | asymptotic (family : Family q)

structure Input (p : Parameter) where
  request : Request p.queue

inductive Decision (p : Parameter) where
  | allocation (x : FiniteReference.Plan p.queue)
  | diffusion (u : Control p.queue p.basis)
  | policies (x : ℕ → FiniteReference.Plan p.queue)

structure Plan (p : Parameter) where
  decision : Decision p

/-- Exact embedding of signed finite costs and possibly infinite objectives. -/
abbrev Value (_ : Parameter) := EReal

variable {p : Parameter}

def domain (d : Input p) : Prop :=
  match d.request with
  | .fixed a | .dispatch a => (FiniteReference.model p.queue).accepts a
  | .workload f z => compatible f ∧ 0 ≤ z
  | .asymptotic f => compatible f ∧
      ∀ n y, eligible f n y → 0 ≤ scaledCost f n y

def admissible (d : Input p) (x : Plan p) : Prop :=
  match d.request, x.decision with
  | .fixed a, .allocation y => (FiniteReference.model p.queue).feasible a y
  | .dispatch a, .allocation y =>
      (FiniteReference.model p.queue).feasible a y ∧ p.rules.nonPreemptive a y
  | .workload f z, .diffusion u => wAdmissible p.stochastic f z p.basis u
  | .asymptotic f, .policies y => allowedSequence f p.rules y
  | _, _ => False

def objective (d : Input p) (x : Plan p) : Value p :=
  match d.request, x.decision with
  | .fixed a, .allocation y => ((FiniteReference.model p.queue).value a y : EReal)
  | .dispatch a, .allocation y => ((FiniteReference.model p.queue).value a y : EReal)
  | .workload f _, .diffusion u => (wCost f p.basis u : EReal)
  | .asymptotic f, .policies y => (upperCost f y : EReal)
  | _, _ => ⊤

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := domain
  feasible := admissible
  observe := fun _ x => x
  value := objective
  sense := .min

theorem attained_iff (d : Input p) (x : Plan p) (v : Value p) :
    ModelJudge.Attains (model p) d x v ↔
    domain d ∧ admissible d x ∧ objective d x = v := by
  constructor
  · rintro ⟨hd, y, hy, eq, hv⟩
    change y = x at eq
    subst y
    exact ⟨hd, hy, hv⟩
  · rintro ⟨hd, hx, hv⟩
    exact ⟨hd, x, hx, rfl, hv⟩

/-- Family index n denotes scale n+1. A lower bound on the infimum
must hold against every feasible allocation, including preemptive ones. -/
def finiteCertificate (p : Parameter) (f : Family p.queue) (n : ℕ)
    (x : FiniteReference.Plan p.queue) (lo hi : ℝ) : Prop :=
  finiteReport f p.rules n x lo hi ∧
  ∀ y, eligible f n y → lo ≤ scaledCost f n y

def infimumCertificate (p : Parameter) (f : Family p.queue) (n : ℕ) (v : ℝ) : Prop :=
  finiteValue f n v

/-- Any filtered space may be chosen. This set uses the actual model
for every choice of basis, keeping the same queue and stochastic operators. -/
def weakCosts (p : Parameter) (f : Family p.queue) (z : ℝ) : Set ℝ≥0∞ :=
  {a | ∃ (w : Basis) (u : Control p.queue w),
    ModelJudge.Attains (model {p with basis := w})
      ⟨.workload f z⟩ ⟨.diffusion u⟩ (a : EReal)}

theorem weakInfimum (p : Parameter) (f : Family p.queue) (z : ℝ)
    (hf : compatible f) :
    sInf (weakCosts p f z) = wValue p.stochastic f z := by
  unfold wValue
  apply congrArg sInf
  ext a
  constructor
  · rintro ⟨w, u, h⟩
    obtain ⟨_, hu, heq⟩ := (attained_iff _ _ _).mp h
    exact ⟨w, u, hu, (EReal.coe_ennreal_injective heq).symm⟩
  · rintro ⟨w, u, hu, rfl⟩
    exact ⟨w, u, (attained_iff _ _ _).mpr ⟨⟨hf, hu.1⟩, hu, rfl⟩⟩

/-- Convergence of finite infima, attainment by the sequence, and agreement
with the weak value remain proof obligations, never feasibility constraints. -/
def limitCertificate (p : Parameter) (f : Family p.queue)
    (x : ℕ → FiniteReference.Plan p.queue) (v : ℝ) : Prop :=
  limitClaim p.stochastic f p.rules x v

end
end WholeReference
