"""Type checking the open family must not generate a verdict."""
from unittest import TestCase
from pathlib import Path
import tempfile
import os
import unittest

from check_parameterized import load_document
from whole import parameterized as api


def doc():
    return dict(version="parameterized-math-1", sense="min",
                bindings={}, roots={"raw":"Public plan"}, axes={},
                extras=[dict(name="cap",type="Real",meaning="External capacity")],
                raw_type="Plan", value_type="Real", observe=["raw"],
                formulas=[dict(kind="constraint",meaning="Positive capacity",expr=["lt",0,["var","cap"]]),
                          dict(kind="objective",meaning="Capacity",expr=["var","cap"])])


class OpenFamily(TestCase):
    def test_conditional_audit_is_ungraded(self):
        from whole import scope_audit as a
        from unittest.mock import patch
        import re
        for name, module, fields, pin, scope in a.TRIALS:
            src = Path(a.__file__).parent / "pair_proofs" / (name + ".lean")
            raw = src.read_bytes().replace(b"\r\n", b"\n")
            self.assertEqual(pin, a.digest(raw))
            names = re.findall(r"(?m)^#print axioms ([\w.]+)$", raw.decode())
            self.assertTrue(names)
            with tempfile.TemporaryDirectory() as tmp:
                w = Path(tmp)
                (w / "WholeReference.lean").write_text(" ".join(fields))
                (w / (module + ".lean")).write_text("stub for evidence binding")
                with a.proof_limits.proof_window(), patch.object(a.basis.rows, "run_lean", return_value="sorryAx"):
                    self.assertIsNone(a.inspect(w, None, module))
                with a.proof_limits.proof_window(), patch.object(a.basis.rows, "run_lean", return_value=""), patch.object(a.basis.rows,"audit") as audit:
                    r = a.inspect(w, None, module)
                    audit.assert_called_once_with("", names)
                    self.assertIs(r["scoring"], False)
                    self.assertEqual(r["scope"], scope)
                    self.assertTrue({"verdict","whole","business_status"}.isdisjoint(r))
                    self.assertEqual(r["compiled_sha256"],a.digest(b"stub for evidence binding"))

    def test_policy_criterion_is_not_an_unconditional_pair_proof(self):
        from whole import family_proofs as proofs
        import re
        name, _, pin, gate, _ = next(t for t in proofs.TRIALS if t[3] == proofs.MATCH)
        body = (Path(proofs.__file__).with_suffix("") / (name + ".lean")).read_bytes().replace(b"\r\n", b"\n")
        self.assertEqual(proofs.digest(body), pin)
        names = re.findall(r"(?m)^#print axioms ([\w.]+)$", body.decode() + gate)
        self.assertTrue({"Matching19.criterion", "Matching19.emptyFleet", "Matching19.twinSeparation"} <= set(names))
        self.assertEqual(proofs.SCOPED[gate], (names[-1], "shared-policy-only"))
        self.assertNotIn("checkedFamilySeparation", names)
        self.assertEqual(len(names), len(set(names)))

    def test_input_obstructions_are_not_pair_refutations(self):
        from whole import family_proofs as proofs
        targets = set()
        for name, _, pin, gate, _ in proofs.TRIALS:
            template = Path(proofs.__file__).with_suffix("") / (name + ".lean")
            self.assertEqual(proofs.digest(template.read_bytes().replace(b"\r\n",b"\n")), pin)
            if gate == proofs.RAIL_SERVICE:
                self.assertIn("checkedInputProjection", gate)
                self.assertIn("Service92.separated", gate)
                self.assertNotIn(gate, proofs.DOMAIN_GATES)
            target = proofs.DOMAIN_GATES.get(gate, "checkedFamilySeparation")
            if gate in proofs.SCOPED:
                target, scope = proofs.SCOPED[gate]
                self.assertNotEqual(scope, "external-inputs-only")
            targets.add(target)
            self.assertTrue(gate.strip().endswith("#print axioms " + target))
            if gate in proofs.DOMAIN_GATES:
                self.assertNotIn("samePairs", gate)
            elif gate == proofs.MATCH:
                self.assertIn("submittedPairs", gate)
                self.assertNotIn("¬ samePairs", gate)
            else:
                self.assertIn("¬ samePairs", gate)
                self.assertIn("externalInputs", gate)
        self.assertEqual(proofs.DOMAIN_GATES[proofs.RAIL], "checkedInputProjection")
        self.assertNotIn("samePairs", proofs.RAIL)
        self.assertEqual(targets, {"checkedInputConflict", "checkedPolicyReduction",
                                   "checkedInterfaceRestriction", "checkedFamilySeparation"})

    def test_open_separation_requires_live_gate(self):
        from whole import family_proofs as family
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            (folder / "WholeReference.lean").write_text("processVisits docksFree finishAt visitCount")
            with patch.object(family.basis.rows, "run_lean", return_value="") as run:
                self.assertIsNone(family.attempt(folder, folder, None, ["samePairs"]))
                self.assertFalse(run.called)
                with family.proof_limits.proof_window():
                    self.assertIsNone(family.attempt(folder, folder, None, ["samePairs", "externalInputs"]))
                self.assertTrue(run.called)
                self.assertFalse((folder / "FamilyGate.lean").exists())
                self.assertIn("checkedFamilySeparation", run.call_args.args[-1])

    def test_fixed_inputs_cannot_see_decision(self):
        m=doc()
        m["extras"][0]["type"]=["Fin",["raw"]]
        with self.assertRaises(ValueError):
            api.validate("P0348",m)

    def test_duplicate_names(self):
        m=doc()
        m["extras"]*=2
        with self.assertRaises(ValueError):
            api.validate("P0348",m)
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/"duplicate.json"
            path.write_text('{"x":0,"x":1}')
            with self.assertRaises(ValueError):
                load_document(path)

    def test_no_user_supplied_grade(self):
        m=doc()
        m["verdict"]="pass"
        with self.assertRaises(ValueError):
            api.validate("P0348",m)

    @unittest.skipUnless(os.getenv("LEAN_BIN"),"uses the pinned Lean environment")
    def test_graph_statement_without_a_grade(self):
        with tempfile.TemporaryDirectory() as d:
            r=api.check("P0348",doc(),d,lean=os.environ["LEAN_BIN"],
                        cache=Path(d)/"cache",compare_public=True)
        self.assertIn("samePairs",r["audited_declarations"])
        self.assertIn("submittedPairs",r["audited_declarations"])
        self.assertFalse(r["scoring"])
        self.assertNotIn("verdict",r)
        self.assertNotIn("family_evidence",r)
