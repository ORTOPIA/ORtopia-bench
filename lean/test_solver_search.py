"""Safety checks for the optional whole-model proof routes."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import proof_limits
from whole import general_kernel as kernel, solver_search as search, solver_vertices as vertices

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
PREFIX = "import PlanGraph\nimport GraphTransfer\nimport Pilot\n"
IDENTITY = {"raw_type": "(GPlan p)", "observe": "x"}


class SearchControls(unittest.TestCase):
    def test_route_templates_select_compiled_fields_and_keep_all_obligations(self):
        from whole import pair_proofs as pairs
        # These are reference symbols. JSON field aliases must never be selectors.
        fields = {
            "Signal477": {"stageOK", "step", "redStart", "redEnd"},
            "ClinicDispatch": {"firstWeekBudget", "followingDays", "couriers", "shipPrev",
                               "processPrev", "routeDistance"},
            "UndirectedCuts": {"insideCost", "clusterDemand", "crosses", "visitsCluster", "ceilR"},
        }
        for name, _, tokens, _, _ in pairs._templates():
            if name in fields:
                self.assertEqual(set(tokens), fields.pop(name))
        self.assertFalse(fields)
        self.assertTrue({"ClusterEdge.roundTrip", "ClusterEdge.allCuts", "ClusterEdge.capacity",
                         "ClusterEdge.sameCost"} <= set(pairs.ALIGNMENTS["UndirectedCuts"][3]))
        self.assertTrue({"Dispatch.retain", "Dispatch.project", "Dispatch.recover", "Dispatch.value"}
                        <= set(pairs.ALIGNMENTS["ClinicDispatch"][3]))

    def test_source_law_graph_is_bound_to_both_modules(self):
        from whole import pair_proofs as pairs
        import re
        checked = set()
        for name, target, _, pin, positive in pairs._templates():
            if name not in pairs.SOURCE_LAWS:
                continue
            checked.add(name)
            raw = (Path(pairs.__file__).with_suffix("") / (name+".lean")).read_bytes().replace(b"\r\n", b"\n")
            gate = pairs._gated(raw, name, target, positive)
            names = re.findall(r"(?m)^#print axioms ([\w.]+)$", gate)
            self.assertEqual(names[-2:], ["checkedSeparation", "checkedSourceGraph"])
            binding = dict(reference_sha256="1"*64, compiled_submission_sha256="2"*64)
            strict = dict(binding, status="different", source_sha256=pin,
                          gate_sha256=pairs.digest(gate.encode()), audit_sha256="3"*64,
                          theorems=names)
            r = dict(stage="lean", interface="default", whole="different", strict_check=strict,
                     proof_route="live-pair-separation", lean_binding=binding)
            self.assertTrue(pairs.certified_laws(r))
            self.assertFalse(pairs.certified_alignment(r))
            strict["compiled_submission_sha256"] = "4"*64
            self.assertFalse(pairs.certified_laws(r))
            strict.update(binding)
            strict["theorems"] = names[:-1]
            self.assertFalse(pairs.certified_laws(r))
        self.assertEqual(checked, set(pairs.SOURCE_LAWS))

    def test_aligned_plans_preserve_the_raw_discrepancy(self):
        from whole import pair_proofs as pairs
        import re
        names = set()
        for name, target, _, pin, positive in pairs._templates():
            raw = (Path(pairs.__file__).with_suffix("") / (name + ".lean")).read_bytes().replace(b"\r\n",b"\n")
            self.assertEqual(pairs.digest(raw), pin)
            exact = pairs._gated(raw, name, target, positive)
            audit = re.findall(r"(?m)^#print axioms ([\w.]+)$", exact)
            self.assertIn(target, audit)
            if name not in pairs.ALIGNMENTS:
                self.assertNotIn("checkedAlignedGraph", audit)
                continue
            names.add(name)
            self.assertFalse(positive)
            self.assertEqual(audit[-2:], ["checkedSeparation", "checkedAlignedGraph"])
            binding = dict(reference_sha256="1"*64, compiled_submission_sha256="2"*64)
            strict = dict(binding, status="different", source_sha256=pin,
                          gate_sha256=pairs.digest(exact.encode()), audit_sha256="3"*64,
                          theorems=audit)
            r = dict(stage="lean", interface="default", whole="different", strict_check=strict,
                     proof_route="live-pair-alignment", lean_binding=binding)
            self.assertTrue(pairs.certified_alignment(r))
            strict["theorems"] = audit[:-1]
            self.assertFalse(pairs.certified_alignment(r))
            strict["theorems"] = audit
            binding["compiled_submission_sha256"] = "4"*64
            self.assertFalse(pairs.certified_alignment(r))
        self.assertEqual(names, set(pairs.ALIGNMENTS))

    def test_real_graph_binds_every_size_and_required_law(self):
        from whole import pilot_numeric as numeric
        for contract, spec in numeric.TRIALS.items():
            binding = {"Submission.lean": "a"*64, "Contract.lean": contract,
                       "Reference.lean": spec[4], "Pilot.lean": numeric.PILOT}
            src, _ = numeric.build(binding)
            gate = src.split("theorem checkedRealGraph", 1)[1]
            indices = "i j k l" if spec[0] == "RealGroups" else "i j k"
            self.assertIn("(" + indices + " : Nat)", gate)
            self.assertIn("⟩, " + ", ".join(indices.split()), gate)
            self.assertIn(spec[2] + " " + indices + "\n", gate)
            for law in ("sub_nonpos", "sub_nonneg"):
                self.assertEqual(law in gate, spec[0] == "RealLabels")
            self.assertIsNone(numeric.build(dict(binding, **{"Reference.lean": "d"*64})))

    def test_numeric_evidence_needs_both_live_audits(self):
        from whole import pilot_numeric as numeric
        for contract, spec in numeric.TRIALS.items():
            binding = {"Submission.lean": "a"*64, "Contract.lean": contract,
                       "Reference.lean": spec[4], "Pilot.lean": numeric.PILOT}
            _, pair = numeric.build(binding)
            self.assertEqual(pair["theorems"][-2:], ["checkedOperators", "checkedRealGraph"])
            pair["audit_sha256"] = "b"*64
            r = dict(stage="lean", interface="default", proof_route="pilot-operator-and-real",
                     whole="different", pilot_binding=dict(binding),
                     numeric_graph=dict(pair, status="equivalent-real", theorem="checkedRealGraph"))
            self.assertFalse(numeric.certified(r))
            r["strict_check"] = dict(pair, status="different", theorem="checkedOperators")
            self.assertTrue(numeric.certified(r))
            r["pilot_binding"]["Submission.lean"] = "c"*64
            self.assertFalse(numeric.certified(r))

    def test_masked_sum_needs_contract_law_and_live_proof(self):
        fields = "uses flow shortage capacity"
        self.assertIsNone(search.solver_pilot.masked_transfer("", fields))
        self.assertIsNone(search.solver_pilot.masked_transfer("sum_mask_swap", "uses"))
        with tempfile.TemporaryDirectory() as directory, proof_limits.proof_window():
            root = Path(directory)
            (root / "Contract.lean").write_text("sum_mask_swap")
            (root / "Reference.lean").write_text(fields)
            def probe(compiler, work, source, samples=0):
                if "maskTransfers" in source:
                    return "equivalent", None, "proof-search-error: rejected"
                return "unknown", None, None
            status, trace = search.prove_contract(probe, None, root, "")
            self.assertEqual("unknown", status)
            self.assertIn("proof-search-error", trace["masked-sum"]["issue"])

    def test_selected_implementation_only_for_a_direct_import(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            stub = "import SelectedModel\nnamespace WholeReference"
            self.assertEqual(search._selected_reference(path, stub), stub)
            (path / "SelectedModel.lean").write_text("structure Plan", encoding="utf-8")
            self.assertEqual(search._selected_reference(path, stub), stub + "\nstructure Plan")
            self.assertEqual(search._selected_reference(path, "-- " + stub), "-- " + stub)
            self.assertEqual(search._selected_reference(path, "import SelectedModelX"), "import SelectedModelX")

    def test_explicit_plan_type_preserves_the_original_candidate(self):
        calls = []

        def probe(compiler, work, source, samples=0):
            calls.append(source)
            return "unknown", None, None

        with proof_limits.proof_window():
            for raw in ("(GPlan p)", "(WholeReference.Plan p)"):
                result, trace = search.prove(probe, None, None, "", "", dict(IDENTITY, raw_type=raw))
                self.assertEqual((result, list(trace)), ("unknown", ["transfer"]))
            self.assertEqual(calls[0], calls[1])
            other = dict(IDENTITY, raw_type="(WholeReference.Plan p)", observe="(Prod.fst x)")
            self.assertEqual(search.prove(probe, None, None, "", "", other), ("unknown", {}))
            self.assertEqual(len(calls), 2)

    def test_stop_after_audit_failure(self):
        check = unittest.mock.Mock(return_value=("equivalent", None, "certificate-audit-error: sorryAx"))
        model = dict(IDENTITY, value="Nat.rec")
        with proof_limits.proof_window():
            status, trace = search.prove(check, None, None, "", "Nat.rec", model)
        self.assertEqual(status, "unknown")
        self.assertTrue(search.audit_error(trace))
        self.assertEqual(check.call_count, 1)

    def test_does_not_treat_a_decoder_as_identity(self):
        check = unittest.mock.Mock()
        self.assertEqual(search.prove(check, None, None, "", "", dict(IDENTITY, observe="x.1")),
                         ("unknown", {}))
        check.assert_not_called()

    def test_deadline_and_budget(self):
        now = [0]

        def timeout(*args):
            self.assertEqual(proof_limits.timeout_seconds(), 45)
            now[0] = 45
            return "unknown", None, "timeout"

        with patch.object(proof_limits, "monotonic", lambda: now[0]), proof_limits.proof_window():
            status, trace = search.prove(timeout, None, None, "", "", IDENTITY)
            self.assertEqual(status, "unknown")
            self.assertEqual(trace["transfer"]["issue"], "attempt-timeout")
            self.assertEqual(proof_limits.timeout_seconds(), 3555)
            self.assertEqual(search.separate(None, None, None, "", "", {}, 0), ("unknown", {}))
            now[0] = 3601
            self.assertEqual(search.separate(None, None, None, "", "", {}, 4), ("unknown", {}))

    def test_structural_priority_and_recovery(self):
        interface = ("WholeReference", "Nat", "Nat", "Nat", "Nat", {"fixed": "WholeReference.model p"})
        model = dict(raw_type="Nat", feasible="True", observe="x", value="x", sense="min")
        for outcome, expected_stage, order in (
                ("equivalent", "lean", ["tree"]),
                ("unknown", "lean", ["tree", "ordinary"]),
                ("audit", "certificate-audit-error", ["tree"])):
            calls = []

            def check(compiler, work, source, samples=0):
                self.assertEqual(samples, 0)
                if "namespace TreeWeights" in source:
                    calls.append("tree")
                    if outcome == "audit":
                        return "equivalent", None, "certificate-audit-error: sorryAx"
                    return outcome, None, None
                calls.append("ordinary")
                return "equivalent", None, None

            with self.subTest(outcome=outcome), proof_limits.proof_window(), tempfile.TemporaryDirectory() as path, \
                    patch.object(kernel.basis.rows, "run_lean", return_value=""), \
                    patch.object(kernel.basis.rows, "LeanWithImports", type(None)), \
                    patch.object(search.solver_tree, "applicable", return_value=True), \
                    patch.object(kernel, "_proof_result", side_effect=check), \
                    patch.object(kernel, "get_budget", return_value=0):
                work = Path(path)
                (work / "WholeReference.lean").write_text("", encoding="utf8")
                result = kernel._one("P0450", work, None, interface, model)
                self.assertEqual(result["stage"], expected_stage)
                self.assertEqual(calls, order)
                if expected_stage == "lean":
                    trace = result["additional_counterexamples"]["rules"]["fixed"]["solver_search"]
                    self.assertEqual(trace["tree-mass"]["status"], outcome)

    def test_reserves_part_of_the_seed_budget(self):
        interface = ("WholeReference", "Nat", "Nat", "Nat", "Nat", {"fixed": "WholeReference.model p"})
        model = dict(raw_type="Nat", feasible="True", observe="x", value="x", sense="min")
        calls = []

        def check(compiler, work, source, samples=0):
            if not samples:
                return "unknown", None, None
            calls.append(samples)
            return "unknown", (samples, 0, None), None

        with proof_limits.proof_window(), tempfile.TemporaryDirectory() as path, \
                patch.object(kernel.basis.rows, "run_lean", return_value=""), \
                patch.object(kernel.basis.rows, "LeanWithImports", type(None)), \
                patch.object(kernel, "_proof_result", side_effect=check), \
                patch.object(kernel, "get_budget", return_value=16), \
                patch.object(search.solver_inputs, "candidates", return_value=[("1", "0")] * 4):
            work = Path(path)
            (work / "WholeReference.lean").write_text("", encoding="utf8")
            result = kernel._one("P0450", work, None, interface, model)
        self.assertEqual(calls, [2, 4, 4, 4, 2])
        counts = result["additional_counterexamples"]["rules"]["fixed"]
        self.assertEqual((counts["attempted"], counts["completed"]), (16, 16))
        self.assertEqual(counts["solver_search"]["separation"]["attempted"], 2)


SMALL = """
namespace WholeReference
abbrev Parameter := Unit
structure Input (p : Parameter) where
  low : ℝ
  high : ℝ
structure Plan (p : Parameter) where
  amount : ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.low ∧ d.low < d.high
  feasible := fun d x => d.low ≤ x.amount ∧ x.amount ≤ d.high
  observe := fun _ x => x
  value := fun _ x => x.amount
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue (_ : GParam) := ℝ
"""

CANDIDATE = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := fun _ => False
  feasible := fun d x => d.low ≤ x.amount ∧ x.amount ≤ d.high
  observe := fun _ x => x
  value := fun _ x => x.amount
  sense := .min
"""

SYSTEM = """
namespace WholeReference
def model (p : ℕ) : ModelJudge.Model (Fin p → Fin 2 → Fin 2 → ℝ) (Fin 2 → ℝ) ℝ where
  Raw := fun _ => Fin 2 → ℝ
  accepts := fun _ => 0 < p
  feasible := fun A x => ∀ w, VertexSearch.simplex w → ∀ t i,
    VertexSearch.dot ((fun (i : Fin 2) k => if i = k then 1 else 0) i)
      (VertexSearch.state A w x t) ≤ ((fun _ : Fin 2 => (1 : ℝ)) i)
  observe := fun _ x => x
  value := fun _ x => x 0
  sense := .min
end WholeReference
def gold := WholeReference.model
def submitted (p : ℕ) : ModelJudge.Model (Fin p → Fin 2 → Fin 2 → ℝ) (Fin 2 → ℝ) ℝ where
  Raw := fun _ => Fin 2 → ℝ
  accepts := fun _ => True
  feasible := fun A x => ∀ (i : Fin 2) (l : List (Fin p)),
    VertexSearch.dot (l.foldr (VertexSearch.pull A) (fun k => if i = k then 1 else 0)) x ≤ 1
  observe := fun _ x => x
  value := fun _ x => x 0
  sense := .min
"""


@unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
class CertifiedSearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.core = kernel._core(LEAN, Path(tmp.name))
        cls.compiler = kernel.basis.with_mathlib(LEAN)

    def test_admission_and_graph_obligations(self):
        private = SMALL.replace("def model", "private def legal {p : Parameter} (d : Input p) : Prop := "
                                "0 ≤ d.low ∧ d.low < d.high\ndef model").replace(
                                    "accepts := fun d => 0 ≤ d.low ∧ d.low < d.high", "accepts := legal")
        cases = [
            ("private domain", private, CANDIDATE.replace("d.low ≤", "d.low <"), "different", 1),
            ("identical", SMALL, CANDIDATE, "unknown", 1),
            ("missing boundary", SMALL, CANDIDATE.replace("d.low ≤", "d.low <"), "different", 1),
            ("wrong cost", SMALL, CANDIDATE.replace("=> x.amount", "=> x.amount + 1"), "different", 1),
            ("no legal data", SMALL.replace("d.low < d.high", "d.low < d.low"),
             CANDIDATE.replace("d.low ≤", "d.low <"), "unknown", 0),
            ("extra private lift", SMALL,
             CANDIDATE.replace("=> GPlan p", "=> GPlan p × Bool")
             .replace("x.amount", "x.1.amount").replace("x => x\n", "x => x.1\n"), "unknown", 1),
        ]
        for case, ref, candidate, expected, admitted in cases:
            with self.subTest(case=case), proof_limits.proof_window():
                prefix = "import Mathlib.Data.Real.Basic\n" + PREFIX + kernel.OPTIONS + ref + candidate
                status, trace = search.separate(kernel._proof_result, self.compiler, self.core, prefix, ref, {}, 1)
                self.assertNotIn("issue", trace)
                self.assertEqual((status, trace["admitted_inputs"]), (expected, admitted))
                self.assertEqual(trace.get("witness_index"), 0 if status == "different" else None)

    def test_vertex_reduction_requires_nonempty_simplex_and_same_bound(self):
        header = "".join(f"import {m}\n" for m in vertices.IMPORTS) + PREFIX + kernel.OPTIONS
        for desc, models, expected in (
            ("all horizons", SYSTEM, "equivalent"),
            ("missing nonemptiness", SYSTEM.replace("0 < p", "True"), "unknown"),
            ("changed limit", SYSTEM.replace("x ≤ 1", "x ≤ 2"), "unknown"),
        ):
            with self.subTest(case=desc):
                source = vertices.source("", {}).replace(vertices.PROOF, vertices.PROOF + models)
                result = kernel._proof_result(self.compiler, self.core, header + source)
                self.assertEqual(result, (expected, None, None))


if __name__ == "__main__":
    unittest.main()
