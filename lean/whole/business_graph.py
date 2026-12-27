"""Replay trusted coordinate changes separately from the pinned identity graph.

Only the data encoder and plan decoder may change. No restriction to an input
intersection, replacement of constraints, value changes, or rewriting a submission.
The ordinary whole-graph receipt remains available even on an unsupported shape.
"""
import subprocess
import proof_limits
from whole import basis
from whole.open_helpers import TACTIC

_TYPED = r"""
namespace BusinessGraph
open ModelJudge
variable {I J P Q V : Type}

/-- The encoder is total on the original instances. The decoder can read
    private variables, but cannot alter their feasibility or objective. -/
def Across (a : Model I P V) (b : Model J Q V) (encode : I → J)
    (decode : (d : I) → b.Raw (encode d) → P) : Prop :=
  a.sense = b.sense ∧ ∀ d, a.accepts d → ∀ plan val,
    PlanGraph.Reachable a d plan val ↔
      ∃ y : b.Raw (encode d), b.feasible (encode d) y ∧
        decode d y = plan ∧ b.value (encode d) y = val

theorem viaEncoding (a : Model I P V) (b : Model J Q V) (encode : I → J)
    (decode : (d : I) → b.Raw (encode d) → P)
    (proof : PlanGraph.Equivalent a
      { Raw := fun i => b.Raw (encode i)
        accepts := fun i => b.accepts (encode i)
        feasible := fun i => b.feasible (encode i)
        observe := decode
        value := fun i => b.value (encode i)
        sense := b.sense }) : Across a b encode decode := proof

/-- Some input formats admit multiple encodings (e.g. a permutation of
    records or a choice of padding). The association is fixed by the judge;
    prove coverage and preserve each observable for EVERY related encoding.
    There is no equality of input types, no converse coverage of irrelevant
    encodings, and no test on the mere intersection of the two domains. -/
structure Related (a : Model I P V) (b : Model J Q V) (same : I → J → Prop)
    (decode : I → (j : J) → b.Raw j → P) : Prop where
  covers : ∀ i, a.accepts i → ∃ j, same i j
  sense : a.sense = b.sense
  graph : ∀ i, a.accepts i → ∀ j, same i j → ∀ plan val,
    PlanGraph.Reachable a i plan val ↔
      ∃ y : b.Raw j, b.feasible j y ∧ decode i j y = plan ∧ b.value j y = val

theorem ofRelated {a : Model I P V} {b : Model J Q V} {same : I → J → Prop}
    {decode : I → (j : J) → b.Raw j → P}
    (rel : Related a b same decode) (encode : I → J)
    (represents : ∀ d, a.accepts d → same d (encode d)) :
    Across a b encode (fun d => decode d (encode d)) :=
  ⟨rel.sense, fun d hd => rel.graph d hd (encode d) (represents d hd)⟩

end BusinessGraph
"""

_PROOFS = {
    "P0215": ("exchange-loading-and-unloading-axes", "Reload.decoded",
              "fun d y => Reload.swapPeriod (p:=p) ((submitted p).observe d y)", r"""
namespace Reload
open WholeReference
def swapPeriod {p : Parameter} (x : Plan p) : Plan p :=
  ⟨x.select, fun b l n m j u t => x.route b l n m j t u⟩
def output (p : GParam) := {submitted p with observe := fun d y => swapPeriod (p:=p) ((submitted p).observe d y)}
theorem excess (a : ℝ) : (if a > 0 then a else 0) = max 0 a := by
  split
  · exact (max_eq_right (le_of_lt (by assumption))).symm
  · exact (max_eq_left (le_of_not_gt (by assumption))).symm
theorem reorder (a b : Prop) [Decidable a] [Decidable b] (r : ℝ) :
    (if a ∧ b then r else 0) = (if b ∧ a then r else 0) := by
  by_cases h : a <;> by_cases h' : b <;> simp [h,h']
theorem mask {n : Nat} (a b c : Fin n) (r : ℝ) :
    (if b.val ≤ c.val ∧ b.val ≥ a.val then r else 0) = (if a ≤ b ∧ b ≤ c then r else 0) :=
  reorder _ _ _
theorem feas (p : GParam) (d : GInput p) (x : GPlan p) :
    (gold p).feasible d (swapPeriod x) ↔ (submitted p).feasible d x := by
  simp only [gold,WholeReference.model,WholeReference.feasible,swapPeriod,submitted,
             bit,arrivals,mask,mul_one,Finset.mul_sum,mul_ite,mul_zero]
  constructor
  · rintro ⟨s,c,b,f⟩
    exact ⟨s,fun m j l u a n t => f a l n m j t u,c,b⟩
  · rintro ⟨s,f,c,b⟩
    exact ⟨s,c,b,fun a l n m j t u => f m j l u a n t⟩
theorem val (p : GParam) (d : GInput p) (x : GPlan p) :
    (gold p).value d (swapPeriod x) = (submitted p).value d x := by
  simp only [gold,WholeReference.model,WholeReference.objective,swapPeriod,submitted,
      penaltyCost,arrivals,bit,excess,mask,mul_one,Finset.mul_sum,mul_ite,ite_mul,
      mul_zero,zero_mul,mul_assoc]
  <;> rfl
theorem decoded (p : GParam) : PlanGraph.Equivalent (gold p) (output p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x hx => ⟨swapPeriod x,(feas p d (swapPeriod x)).mp hx,rfl,(val p d (swapPeriod x)).symm⟩
  · exact fun d _ y hy => ⟨swapPeriod y,(feas p d y).mpr hy,rfl,val p d y⟩
end Reload

"""),
    "P0473": ("recover-order-from-price-and-order-triple", "RecoverOrder.orderEquivalent",
              "fun d y => RecoverOrder.decode p d y", r"""
namespace RecoverOrder
def decode (p : GParam) (d : GInput p) (y : (submitted p).Raw d) : GPlan p :=
  let actual := (submitted p).observe d y
  ⟨actual.subsidy, actual.price, y.2.2⟩
def output (p : GParam) := {submitted p with observe := decode p}
theorem curve (q m : ℝ) :
    (if q - m ≤ -1 then q else if q - m ≥ 1 then m else m - ((1-(q-m))*(1-(q-m)))/4) =
    (if q ≤ m - 1 then q else if m + 1 ≤ q then m else m - (m + 1 - q)^2 / 4) := by
  simp only [show (q - m ≤ -1) = (q ≤ m - 1) by apply propext; constructor <;> intro h <;> linarith,
      show (q - m ≥ 1) = (m + 1 ≤ q) by apply propext; constructor <;> intro h <;> linarith,
      show (1-(q-m))*(1-(q-m)) = (m+1-q)^2 by ring]
-- The last public coordinate can encode units or the expected sales
-- implied by the privately retained order. Uniformly verify that encoding.
def expected (r price q : ℝ) : ℝ :=
  let m := 8 - 2 * (price - r)
  if q ≤ m - 1 then q else if m + 1 ≤ q then m else m - (m + 1 - q)^2 / 4
theorem verifiedReport (p : GParam) :
    (∀ d y, (submitted p).observe d y = (⟨y.1,y.2.1,y.2.2⟩ : GPlan p)) ∨
    (∀ d y, (submitted p).observe d y =
       (⟨y.1,y.2.1,expected y.1 y.2.1 y.2.2⟩ : GPlan p)) := by
  first
  | left; intro d y; rfl
  | right; intro d y; simp only [submitted,expected,curve] <;> rfl
#print axioms verifiedReport
theorem orderEquivalent (p : GParam) : PlanGraph.Equivalent (gold p) (output p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    refine ⟨(x.subsidy,x.price,x.units), ?_, rfl, ?_⟩
    · simp only [gold,WholeReference.model,output,submitted,curve] at hx ⊢
      ortopia_open hx [admitted, profit, sales]
      obtain ⟨a,⟨b,c,e⟩,q,r⟩ := hx
      exact ⟨⟨a,c,b,e⟩,fun h k hk => r h k ⟨hk.2.1,hk.1,hk.2.2⟩,q⟩
    · simp only [gold,WholeReference.model,output,submitted,curve]
      rfl
  · intro d hd y hy
    refine ⟨⟨y.1,y.2.1,y.2.2⟩, ?_, rfl, ?_⟩
    · simp only [gold,WholeReference.model,output,submitted,curve] at hy ⊢
      ortopia_open hy [admitted, profit, sales]
      obtain ⟨⟨a,c,b,e⟩,r,q⟩ := hy
      exact ⟨a,⟨b,c,e⟩,q,fun h k hk => r h k ⟨hk.2.1,hk.1,hk.2.2⟩⟩
    · simp only [gold,WholeReference.model,output,submitted,curve]
      rfl
end RecoverOrder

"""),
}


def source(pid, gold):
    _, theorem, decode, proof = _PROOFS[pid]
    return (f"def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := {gold}\n"
            + TACTIC + _TYPED + proof + f"""
theorem verifiedAcross (p : GParam) :
    BusinessGraph.Across (gold p) (submitted p) id ({decode}) :=
  BusinessGraph.viaEncoding _ _ _ _ ({theorem} p)
end
#print axioms verifiedAcross
""")


def check(pid, compiler, work, prefix, gold):
    if pid not in _PROOFS:
        return None
    proof_limits.mark_phase("business-reformulation")
    try:
        with proof_limits.attempt_window(300):
            output = basis.rows.run_lean(compiler, work, ["--stdin"], prefix + source(pid, gold))
        names = ["verifiedAcross"]
        if pid == "P0473":
            names.append("RecoverOrder.verifiedReport")
        basis.rows.audit(output, names)
    except (ValueError, subprocess.TimeoutExpired) as error:
        return {"status": "unresolved", "detail": str(error)[:500]}
    return {"status": "equivalent", "decoder": _PROOFS[pid][0], "input": "identity",
            "certificate": "verifiedAcross", "theorems": names, "scope": "all-reference-instances"}


def cost_gate(pid, gold):
    from whole import middle187_risk
    _, lemmas, _ = middle187_risk.alternatives(pid)
    return (f"def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := {gold}\n"
            + lemmas + """
theorem separatedByCost :
    (gold TailRisk.p).accepts TailRisk.d ∧
    (gold TailRisk.p).sense = .min ∧ (submitted TailRisk.p).sense = .min ∧
    (∀ x, (gold TailRisk.p).feasible TailRisk.d x → 0 ≤ (gold TailRisk.p).value TailRisk.d x) ∧
    (∀ b : ℝ, ∃ z, (submitted TailRisk.p).feasible TailRisk.d z ∧
      (submitted TailRisk.p).value TailRisk.d z < b) :=
  ⟨TailRisk.admitted, rfl, rfl, TailRisk.lower, TailRisk.unbounded⟩
end
#print axioms separatedByCost
""")


def boundedness(pid, compiler, work, prefix, gold):
    """A reference lower bound and a cofinal family of submitted costs."""
    if pid != "P0431":
        return None
    text = prefix + cost_gate(pid, gold)
    proof_limits.mark_phase("business-cost")
    try:
        with proof_limits.attempt_window(300):
            output = basis.rows.run_lean(compiler, work, ["--stdin"], text)
        basis.rows.audit(output, ["separatedByCost"])
    except (ValueError, subprocess.TimeoutExpired):
        return None
    result = {"certificate": "separatedByCost", "input": "TailRisk.d",
              "reference_lower_bound": 0, "submission": "unbounded-below"}
    from unified import native39
    native39.attach(pid, result, text, output, ["separatedByCost"], work)
    return result


def classify(result):
    """Explain what is established, independently of the frozen strict score."""
    from whole import late187
    strict = result.get("whole")
    if result.get("stage") != "lean":
        return
    pid = result["problem"]
    if result.get("objective_obstruction") and strict == "different":
        result["business_status"] = "different-objective-boundedness"
        return
    if result.get("business_status") in (
            "equivalent-under-interpretation", "counterexample-needs-review", "equivalent-real",
            "conditional-equivalence", "different-at-fixed-coordinates", "separated-observable",
            "separated-feasibility", "separated-cost", "equilibrium-recovered",
            "forward-transfer", "partial-lemma", "separated-constraint", "convention-dependent"):
        return
    if strict == "equivalent" or result.get("business_status") == "equivalent":
        result["business_status"] = "equivalent"
        return
    if result.get("feasible_domain_certificate", {}).get("status") == "equivalent":
        result["business_status"] = "equivalent-on-feasible-decisions"
        return
    if result.get("arithmetic_certificate", {}).get("status") == "conditional-equivalence":
        result["business_status"] = "conditional-on-arithmetic-laws"
        return
    if result.get("diagonal_certificate", {}).get("status") == "conditional-equivalence":
        result["business_status"] = "conditional-on-input-assumptions"
        result["review_scope"] = "diagonal distance and service threshold"
        return
    if strict in ("different", "convention-dependent"):
        # Hints direct a reviewer, never decide a verdict. A different
        # submission can also separate these graphs for another reason.
        hints = {"P0154": "self-precedence indicators and braking limits",
                 "P0347": "diagonal distance and service threshold",
                 "P0353": "terminal stop numbering",
                 "P0490": "inventory on unused coordinates",
                 **late187.SCOPE_SENSITIVE}
        result["business_status"] = "counterexample-needs-review"
        if pid in hints:
            result["review_scope"] = hints[pid]
    else:
        result["business_status"] = "unresolved"

