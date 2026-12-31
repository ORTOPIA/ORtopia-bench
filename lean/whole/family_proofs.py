"""Check separations of open families, separately from scored submissions.

Field names only select proof attempts. The final gate binds every witness
to the generated externalInputs and samePairs in this very Lean process.
"""
from pathlib import Path
import hashlib
import re
import subprocess

import proof_limits
from whole import basis


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


# An external bound may vary, but the same public input must work for
# every positive value of that bound. The remaining parameters are witnesses,
# not universally quantified. No claim about optimality follows.
GATE = """
theorem checkedFamilySeparation :
    ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧
      ∀ M : ℝ, 0 < M → ∃ a b c e f,
        externalInputs p d M a b c e f ∧ ¬ samePairs p d M a b c e f :=
  ⟨VisitCut.p, VisitCut.data, VisitCut.admitted,
    fun M h => ⟨_, _, _, _, _, VisitCut.separation M h⟩⟩
#print axioms checkedFamilySeparation
"""
SHARED = """
theorem checkedFamilySeparation :
    ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧
      (∃ a b c e f g h, externalInputs p d a b c e f g h) ∧
      ∀ a b c e f g h, ¬ samePairs p d a b c e f g h :=
  ⟨SharedFallback.p, SharedFallback.data, SharedFallback.admitted,
    ⟨_, _, _, _, _, _, _, SharedFallback.compatible⟩, SharedFallback.separation⟩
#print axioms checkedFamilySeparation
"""
DEMAND = """
theorem checkedFamilySeparation :
    (WholeReference.model Demand518.p).accepts Demand518.data ∧
    ∀ y : Demand518.Buy, ∀ k : Demand518.Kernel,
      externalInputs Demand518.p Demand518.data Demand518.theta Demand518.ctxt
        Demand518.visible y Demand518.cond Demand518.contextCDF k Demand518.visibleEvent ∧
      ¬ samePairs Demand518.p Demand518.data Demand518.theta Demand518.ctxt
        Demand518.visible y Demand518.cond Demand518.contextCDF k Demand518.visibleEvent :=
  ⟨Demand518.admitted, Demand518.separation⟩
#print axioms checkedFamilySeparation
"""
RAIL = """
theorem checkedInputProjection :
    (∃ d : GInput (), (WholeReference.model ()).accepts d ∧
      ∃ a b c e f, externalInputs () d a b c e f) ∧
    (∃ d : GInput (), (WholeReference.model ()).accepts d ∧
      ¬ ∃ a b c e f, externalInputs () d a b c e f) ∧
    (∀ p : GParam, ∀ d : GInput p, (WholeReference.model p).accepts d →
      ((∃ a b c e f, externalInputs p d a b c e f) ↔
       ∀ r : Bool, ∀ i : Fin (d.earliest r).length,
        d.available (d.disruptedCar r i.val) = (d.earliest r).get i)) :=
  ⟨⟨_, RailScope92.sampleBoth.1, _, _, _, _, _, RailScope92.sampleBoth.2⟩,
    ⟨_, RailScope92.inputGap⟩, fun _ _ h => RailScope92.publicDomainProjection h⟩
#print axioms checkedInputProjection
"""
RAIL_SERVICE = RAIL + """
theorem checkedFamilySeparation :
    ∃ d : GInput (), (WholeReference.model ()).accepts d ∧
      (∃ a b c e f, externalInputs () d a b c e f) ∧
      ∀ a b c e f, ¬ samePairs () d a b c e f :=
  ⟨Service92.data, Service92.separated⟩
#print axioms checkedFamilySeparation
"""
CONFLICT = """
theorem checkedInputConflict :
    ∀ p : GParam, ∀ d : GInput p, (WholeReference.model p).accepts d →
      ¬ ∃ a b c e f g h, externalInputs p d a b c e f g h := by
  rintro p d ok ⟨a,b,c,e,f,g,h,old⟩
  exact RailScope92.originalDomainsDisjoint ok old
#print axioms checkedInputConflict
"""
DOMAIN_GATES = {RAIL: "checkedInputProjection", CONFLICT: "checkedInputConflict"}
SIGNAL = """
theorem checkedFamilySeparation :
    ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧
      ∃ a b c e f g h i, externalInputs p d a b c e f g h i ∧
        ¬ samePairs p d a b c e f g h i :=
  ⟨Traffic364.net, Traffic364.data, Traffic364.admitted, _, _, _, _, _, _, _, _,
    Traffic364.difference.2⟩
#print axioms checkedFamilySeparation
"""
STOCK = """
theorem checkedInterfaceRestriction :
    ((WholeReference.model Stock515.p).accepts Stock515.data ∧
      externalInputs Stock515.p Stock515.data Stock515.encode Stock515.info
        Stock515.noise Stock515.tests Stock515.finiteLone ∧
      ∀ c f q b l, ¬ samePairs Stock515.p Stock515.data c f q b l) ∧
    ((WholeReference.model FairShock515.p).accepts FairShock515.data ∧
      externalInputs FairShock515.p FairShock515.data FairShock515.code FairShock515.info
        FairShock515.kernel FairShock515.tests FairShock515.finiteL1 ∧
      samePairs FairShock515.p FairShock515.data FairShock515.code FairShock515.info
        FairShock515.kernel FairShock515.tests FairShock515.finiteL1) :=
  ⟨⟨Stock515.admitted, Stock515.external, Stock515.separation⟩,
    FairShock515.admitted, FairShock515.external, FairShock515.same⟩
#print axioms checkedInterfaceRestriction
"""
MATCH = """
theorem checkedPolicyReduction :
    ∀ p : GParam, ∀ d : GInput p, ∀ a b c e f g,
      (WholeReference.model p).accepts d →
        (samePairs p d a b c e f g ↔
          ∀ y : GPlan p, (∃ v, submittedPairs p d a b c e f g y v) ↔
          ∃ x : WholeReference.Run p, (WholeReference.model p).feasible d x ∧ x.policy = y) :=
  fun _ d a b c e f g ok => Matching19.reduceToPolicies d a b c e f g ok
#print axioms checkedPolicyReduction
"""
SCOPED = {
    STOCK: ("checkedInterfaceRestriction", "interface-restriction"),
    MATCH: ("checkedPolicyReduction", "shared-policy-only"),
}
TRIALS = (
    ("SignalCounter364", ("maxGreen", "controlInterval", "periodic", "desired"),
     "aad17180503c59fddcacd1384d731532f4034d72676d6a1e692dfa89c8787682", SIGNAL,
     "admitted-signal-policy-excluded"),
    ("Stock515", ("inMenu", "stock", "almostSure", "observed", "rate"),
     "7f7d17506a0aadfbc81207698222a5c89839ce850d9e26db7829741ccfe1a9e1", STOCK,
     "missing-inventory-policy-condition-and-random-subfamily"),
    ("Match19", ("independentSeed", "riderRate", "recommendation", "matchedBefore"),
     "0c3f8027eeb8122506764e56e04ab2a4ede92b1b08bdef2bce18a3880281b3e9", MATCH,
     "value-agrees-on-shared-policies"),
    ("VisitCut", ("processVisits", "docksFree", "finishAt", "visitCount"),
     "8edfbd4c48a5b77b82cfe536aef6643caee5932ab89bed0d8efcc715a5c7eb20", GATE,
     "admitted-fixed-input-for-each-positive-bound-not-samePairs"),
    ("SharedFallback", ("roundTrip", "siteCoeff", "applicable", "covarianceRoot"),
     "c60918d9871a827b8995413da816346663e4cd60f46b615a779ddfb2ea0f0bab", SHARED,
     "admitted-extendible-input-no-external-parameters-match"),
    ("Demand518", ("openingInfo", "viewProb", "cluster", "slope"),
     "96061754b74ba9f891090e8fa54dfeff475a0a69eaae973db97232e711268b6d", DEMAND,
     "admitted-input-no-purchase-or-menu-kernel-matches"),
    ("RailExist92", ("referenceEta", "disruptedCar", "earliest", "available"),
     "db6afdb392f0a880b4d42db305006952bf3deb7df8582f9dff7dbe4732be91c2", RAIL_SERVICE,
     "reindexed-services-separated-on-shared-input"),
    ("Direction92", ("referenceEta", "disruptedCar", "earliest", "available"),
     "bbc9f2598a1c3ac3b9e6f9392960ad300656ffde033c532ae0b2ff699b4e42e6", CONFLICT,
     "no-common-input"),
)


def attempt(work, out, compiler, declarations):
    if not {"externalInputs", "samePairs"} <= set(declarations):
        return None
    ref = work / "WholeReference.lean"
    if not ref.is_file():
        return None
    reference = ref.read_bytes()
    for name, fields, pin, gate, claim in TRIALS:
        if not all(s.encode() in reference for s in fields) or proof_limits.expired():
            continue
        trial = Path(__file__).with_suffix("") / (name + ".lean")
        try:
            raw = trial.read_bytes().replace(b"\r\n", b"\n")
            if digest(raw) != pin:
                raise ValueError("Unpinned proof source")
            source = raw + gate.encode()
            names = re.findall(r"(?m)^#print axioms ([\w.]+)$", source.decode())
            target, scope = SCOPED.get(gate, ("checkedFamilySeparation", "external-inputs-only"))
            if gate in DOMAIN_GATES:
                target, scope = DOMAIN_GATES[gate], "input-domain-only"
            if not names or names[-1] != target:
                raise ValueError("Missing separation gate")
            # Long chains of individually audited lemmas share the same
            # outer proof deadline. Allow time for their combined elaboration.
            with proof_limits.attempt_window(max(55, min(210, 4 * len(names)))):
                log = basis.rows.run_lean(compiler, work, ["-j1", "--stdin"], source.decode())
                if "sorryAx" in log or "declaration uses 'sorry'" in log:
                    raise ValueError("Incomplete proof")
                basis.rows.audit(log, names)
            if proof_limits.expired():
                return None
        except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired) as error:
            (out / (name + "-error.log")).write_text(str(error), encoding="utf8")
            continue
        (out / "FamilyGate.lean").write_bytes(source)
        (out / "family-audit.log").write_bytes(log.encode())
        return dict(scope=scope, scoring=False,
                    claim=claim,
                    trial=name, proof_sha256=pin, gate_sha256=digest(source),
                    audit_sha256=digest(log.encode()), theorems=names,
                    reference_sha256=digest(reference),
                    compiled_sha256=digest((work / "Parameterized.lean").read_bytes()))
    return None
