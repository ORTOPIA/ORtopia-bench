"""Optional trajectory coordinates for the policy problem in (1), (7), (8).

The flow-only contract is still evaluated separately. No LP result can be
lifted by this route. All terms below are closed operators from the audited
physical service library. Never splice participant text into the Lean file.
"""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import tempfile

import proof_limits
from whole import basis, general_kernel
from . import templates


VERSION = "queue-policy-1"
SOURCE = "673d2185945b5810f101e6bc103b96db10d822ef86b4a9e35b0668cc654760b6"
LIB = "6cb5928a9926d2e3c6b789cc62658b2fafd9eb8b0a52f595ec4878172c9967ba"
TERMS = {
    "sense": {"max": ".max", "min": ".min"},
    "implementation": {"same-observations-same-actions": "Visible40.sameInfo obs x",
                       "single-history-map": "Visible40.policy obs x",
                       "unrestricted": "True"},
    "information": {"stopping-times": "causal d x", "unrestricted": "True"},
    "service": {"nonpreemptive-distinct-arrivals": "(∀ᵐ w ∂d.law, legal d x w)",
                "unrestricted": "True"},
    "stability": {"nonnegative-limit-by-slot": "positiveStable d x",
                  "finite-limit-by-customer": "stable d x", "none": "True"},
    "workload": {"capacity-and-utilization-by-slot": "useRate d x",
                 "capacity-by-customer": "workload d x", "none": "True"},
    "objective": {"rate-by-slot": "submittedRate d x",
                  "expected-rate-by-customer": "referenceRate d x",
                  "cumulative": "submittedRate d x * d.horizon"},
}


STAGES = {
    "dispatch": {"arrivals-and-reassigned-waiters": "translatedRoute",
                 "by-job-status": "paperRoute"},
    "selection": {"greatest-all-action-index": "IsGreatest (Set.range score) (score a)",
                  "least-all-action-index": "IsLeast (Set.range score) (score a)"},
}
STAGE_PIN = "544bea61ddb4e54a08211f711021e8b0eb90904f64603efbe1dcdc8d87198b8c"
STAGE_NAMES = ["Episodes40." + name for name in (
    "pathRoute", "route", "fcfs", "completion", "update", "lineIndex", "indices",
    "unknown", "choose", "rebuild", "fromEvents",
)] + ["Feedback40.reroute", "Feedback40.choice"]


def schema():
    return {
        "version": VERSION,
        "decision": "Assignment and start time for every service slot, on a common observation space.",
        "fields": {k: list(choices) for k, choices in TERMS.items()},
        "optional_episodes": {k: list(choices) for k, choices in STAGES.items()},
        "episodes_scope": "If included, both dispatch and selection are required. Use actual completions, FCFS, and all-line UCB indices. These rules concern the episodic implementation only.",
        "operators": {
            "same-observations-same-actions": "Identical visible histories imply identical assignments by time t, also across different unknown means.",
            "single-history-map": "One map of the visible history implements the decisions in all environments.",
            "stopping-times": "Each assignment by time t is measurable in the visible history at t.",
            "nonpreemptive-distinct-arrivals": "Start after arrival and previous finishes, each job at most once.",
            "nonnegative-limit-by-slot": "For each class, arrivals minus expected slot completions has a finite nonnegative limit.",
            "finite-limit-by-customer": "Same population limit using the distinct completed customers.",
            "capacity-and-utilization-by-slot": "Expected slot completions obey net capacity at every time and utilization at positive times.",
            "capacity-by-customer": "Time times net speed bounds expected completed customers, including at zero.",
            "rate-by-slot": "Mean-weighted sum of expected slot completions divided by the positive evaluation time.",
            "expected-rate-by-customer": "Expectation of the mean-weighted completed customer count divided by time.",
            "cumulative": "Total mean-weighted expected completions, without time normalization.",
        },
        "scope": "Equations (1), (7), (8) for any common routing family, including restrictions on how decisions use observations.",
    }


def compile_policy(doc):
    fields = TERMS if "dispatch" not in doc and "selection" not in doc else {**TERMS, **STAGES}
    if set(doc) != {"version", *fields} or doc.get("version") != VERSION:
        raise ValueError("Expected a complete queue-policy-1 document")
    for key, choices in fields.items():
        if type(doc[key]) is not str or doc[key] not in choices:
            raise ValueError("Unknown policy operator for " + key)
    return {k: choices[doc[k]] for k, choices in fields.items()}


def reference():
    # These definitions and infrastructure lemmas precede the archived
    # candidate. Reuse only the physical model, never its comparison result.
    text = templates.source(LIB).decode("utf8")
    part = text[text.index("namespace Physical"):text.index("def original (I J Ω")]
    return """import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import PlanGraph
open Classical
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxRecDepth 6400
noncomputable section
""" + part + "end Physical\nend\n" + """namespace Visible40
open Physical
variable {Θ H I J Ω : Type}
def byTime (r : Rule I J Ω) (w : Ω) (t : ℝ) (u : Slot J) (a : Job I) :=
  r.assignment w u = some a ∧ r.start w u ≤ t

-- History includes previously revealed payoffs, jobs and private draws but
-- never the hidden payoff parameter. A single map works for all worlds.
def policy (obs : Θ → Ω → ℝ → H) (x : Θ → Rule I J Ω) :=
  ∃ f : H → ℝ → Slot J → Job I → Prop,
    ∀ θ w t u a, f (obs θ w t) t u a ↔ byTime (x θ) w t u a

def sameInfo (obs : Θ → Ω → ℝ → H) (x : Θ → Rule I J Ω) :=
  ∀ θ θ' w w' t, obs θ w t = obs θ' w' t →
    ∀ u a, byTime (x θ) w t u a ↔ byTime (x θ') w' t u a

theorem factor (obs : Θ → Ω → ℝ → H) (x : Θ → Rule I J Ω) :
    policy obs x ↔ sameInfo obs x := by
  constructor
  · rintro ⟨f,hf⟩ θ θ' w w' t he u a
    rw [← hf,← hf θ' w' t u a,he]
  · intro h
    refine ⟨fun y t u a => ∃ j z, obs j z t = y ∧ byTime (x j) z t u a,?_⟩
    intro θ w t u a
    exact ⟨fun ⟨j,z,e,b⟩ => (h j θ z w t e u a).mp b,fun b => ⟨θ,w,rfl,b⟩⟩
end Visible40
"""


def candidate(terms):
    return """open Physical MeasureTheory
noncomputable section
set_option linter.unusedVariables false in
def implementation40 {{Θ H I J Ω : Type}} (obs : Θ → Ω → ℝ → H)
    (x : Θ → Rule I J Ω) := {implementation}
def submitted40 (I J Ω : Type) [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (family : Market I J Ω → Rule I J Ω → Prop) :
    ModelJudge.Model (Market I J Ω) (Rule I J Ω) ℝ where
  Raw := fun _ => Rule I J Ω
  accepts := fun _ => True
  feasible := fun d x => family d x ∧ {information} ∧ {service} ∧
    {stability} ∧ {workload}
  observe := fun _ x => x
  value := fun d x => {objective}
  sense := {sense}
end
""".format(**terms)


def episodic(terms):
    body = Path(__file__).with_name("episodes40.lean").read_text(encoding="utf8")
    if sha256(body.encode()).hexdigest() != STAGE_PIN:
        raise ValueError("Changed episodic definitions")
    return body, """open Episodes40
noncomputable section
open scoped ENNReal
def routing40 {{A J : Type}} (stage : Stage) (prev : Option A) (now : A) (old fresh : J) :=
  {dispatch} stage prev now old fresh
def actions40 {{A E : Type}} [Fintype E] (k : ℕ) (x : A → E → ℝ)
    (before after : E → ℕ) (y : E → ℕ → ℝ) (a : A) :=
  let score := previous k (fun b => translatedIndex (x b)
    (fun e => translatedLine k (collect (before e) (after e) (y e))))
  {selection}
end
""".format(**terms)


def verify(terms, lean):
    folder = basis.rows.problem_dirs()["P0468"]
    if sha256((folder / "mathematical_model.tex").read_text(encoding="utf8").encode()).hexdigest() != SOURCE:
        raise ValueError("Source mathematical definition changed")
    ref, sub = reference(), candidate(terms)
    gate = Path(__file__).with_suffix(".lean").read_text(encoding="utf8")
    if sha256(gate.encode()).hexdigest() != GATE:
        raise ValueError("Changed policy proof")
    extra = []
    if "dispatch" in terms:
        definitions, feedback = episodic(terms)
        ref += definitions
        sub += feedback
        gate += """namespace Feedback40
open Episodes40
theorem reroute {A J : Type} (stage : Stage) (prev : Option A) (now : A) (old fresh : J) :
    paperRoute stage prev now old fresh = routing40 stage prev now old fresh := by
  first | exact pathRoute _ _ _ _ _ | rfl

theorem choice {A E B : Type} [Fintype E] [Fintype B] (k : ℕ) (x : A → E → ℝ)
    (line : B → E) (finish : B → ℝ) {s t : ℝ} (st : s ≤ t) (y : E → ℕ → ℝ) (a : A) :
    let n := fun e => cumulative line finish e s
    let m := fun e => interval line finish e s t
    let r := fun e => cumulative line finish e t
    let u := previous k (fun b => paperIndex (x b) (fun e =>
      paperLine k (n e + m e, (∑ i ∈ Finset.range (n e), y e i) +
        ∑ i ∈ Finset.range (m e), y e (n e + i))))
    (∀ b, u b ≤ u a) ↔ actions40 k x n r y a := by
  exact fromEvents k x line finish st y a
end Feedback40
#print axioms Feedback40.reroute
#print axioms Feedback40.choice
"""
        extra = STAGE_NAMES
    with tempfile.TemporaryDirectory(prefix="ortopia-policy-") as tmp:
        work = Path(tmp)
        proof_limits.mark_phase("physical-policy")
        cache = Path(os.environ.get("RCO_WHOLE_CORE_CACHE", work / "core"))
        common = general_kernel._core(lean, cache)
        for file in ("ModelJudge.olean", "PlanGraph.olean"):
            shutil.copyfile(common / file, work / file)
        compiler = basis.with_mathlib(lean)
        src = ref + sub + gate
        try:
            out = basis.rows.run_lean(compiler, work, ["--stdin"], src)
        except ValueError as exc:
            if "error: " not in str(exc) or "error: unknown" in str(exc) or "warning:" in str(exc):
                raise
            return dict(stage="proof-unavailable", whole="unknown", scope=VERSION,
                        reason="Could not prove the submitted policy equations.")
        names = ["Visible40.factor", "Physical.count", "Physical.integrable", "Physical.limits", "Physical.utilization",
                 "Physical.finiteRate", "Queue40.equivalent", "Queue40.uniform"] + extra
        basis.rows.audit(out, names)
        return dict(stage="lean", whole="equivalent", certificate="universal-whole-equivalence",
                    proof_route="physical-policy", scope=VERSION, format=VERSION,
                    policy_check=dict(episodic_rules=bool(extra), theorems=names, source_sha256=sha256(src.encode()).hexdigest(),
                                      manuscript_sha256=SOURCE, audit_sha256=sha256(out.encode()).hexdigest()),
                    lean_binding=dict(compiled_submission_sha256=sha256(sub.encode()).hexdigest(),
                                      reference_sha256=sha256(ref.encode()).hexdigest()))


GATE = "f9c8cd6f863289938c2fa2ae13487f85e3f26361a658a02ae86dac051216804d"
