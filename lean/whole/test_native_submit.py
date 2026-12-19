"""Exercise native scoring from contestant JSON, including independent model errors."""
import json
import os
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from whole import submit
from whole.submit_example import sample
from whole.submit_menus import menu_sample
from whole.submit_relief import relief_sample
from whole.submit_robots import robot_sample
from whole.submit_ac import ac_sample
from whole.submit_rideshare import rideshare_sample
from whole.submit_storage import storage_sample
from whole.submit_hubs import hub_sample
from whole.submit_electric_dispatch import electric_sample
from whole.submit_personalization import personalization_sample
from whole.submit_wildfire import wildfire_sample
from whole.submit_acquisition import acquisition_sample
from whole.submit_portfolio import portfolio_sample
from whole.submit_assortment import assortment_sample
from whole.submit_surgery import surgery_sample
from whole.submit_mines import mine_sample


def encoded(doc):
    return json.dumps(doc, ensure_ascii=False).encode("utf-8")


class NativeASTTests(unittest.TestCase):
    def check_score(self, pid, build):
        good = build()
        result = submit.evaluate(pid, encoded(good), os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"], result["whole"]), ("correct", "equivalent"))
        self.assertTrue(all(row["status"] == "equivalent" for group in
                            (result["source_formulas"], result["input_conditions"]) for row in group.values()))
        for row in good["formulas"]:
            if row["kind"] == "objective":
                row["expr"] = 0
        result = submit.evaluate(pid, encoded(good), os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"], result["whole"]), ("not-passed", "different"))
        self.assertEqual(result["source_formulas"]["objective"]["status"], "different")

    def test_dispatch(self):
        self.check_score("P0210", sample)

    def test_menus(self):
        self.check_score("P0111", menu_sample)

    def test_relief(self):
        self.check_score("P0310", relief_sample)

    def test_robots(self):
        self.check_score("P0347", robot_sample)

    def test_storage_optional_target(self):
        doc = storage_sample()
        result = submit.evaluate("P0062", encoded(doc), os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"],result["whole"]),("correct","equivalent"))
        next(row for row in doc["formulas"] if row["meaning"] == "可选期末储能目标约束")["expr"] = ["true"]
        result = submit.evaluate("P0062", encoded(doc), os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"],result["whole"]),("not-passed","different"))
        self.assertEqual(result["source_formulas"]["M11"]["status"],"different")

    def test_hub_cost_and_embedding(self):
        self.check_score("P0063", hub_sample)
        doc = hub_sample()
        next(d for d in doc["symbols"] if d["sort"]=="embedding")["sort"]="index"
        self.assertEqual(submit.evaluate("P0063",encoded(doc),None)["stage"], "mapping-unresolved")

    def test_electric_single_assignment(self):
        doc = electric_sample()
        result = submit.evaluate("P0451",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"],result["whole"]),("correct","equivalent"))
        doc["formulas"][1]["expr"]=["true"]
        result = submit.evaluate("P0451",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["whole"],result["source_formulas"]["M4"]["status"]),("different","different"))

    def test_group_personalization(self):
        self.check_score("P0045", personalization_sample)

    def test_no_wait_recovery_transfer(self):
        doc=surgery_sample()
        result=submit.evaluate("P0012",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"],result["whole"]),("correct","equivalent"))
        next(r for r in doc["formulas"] if r["meaning"]=="手术与术后恢复之间无等待")["expr"]=["true"]
        result=submit.evaluate("P0012",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["source_formulas"]["9"]["status"],result["whole"]),("different","different"))

    def test_mine_quality_coordinates(self):
        doc=mine_sample()
        result=submit.evaluate("P0215",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"],result["whole"]),("correct","equivalent"))
        node=next(r["expr"] for r in doc["formulas"] if r["meaning"]=="逐港口产品属性质量上偏差定义")
        while node[0] in ("all","allIn"):
            node=node[-1]
        node[2]=["add",node[1],1]
        result=submit.evaluate("P0215",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["source_formulas"]["upper-affine"]["status"],result["whole"]),("different","different"))

    def test_assortment_positive_denominator(self):
        doc=assortment_sample()
        result=submit.evaluate("P0095",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"],result["whole"]),("correct","equivalent"))
        doc["formulas"][0]["expr"]=["not",["eq",["at","c"],0]]
        result=submit.evaluate("P0095",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["input_conditions"]["cPositive"]["status"],result["whole"]),("different","different"))

    def test_portfolio_feasible_range(self):
        doc=portfolio_sample()
        result=submit.evaluate("P0074",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"],result["whole"]),("correct","equivalent"))
        row=next(r for r in doc["formulas"] if r["meaning"]=="收益阈值属于给定可行集合")
        row["expr"]=["true"]
        result=submit.evaluate("P0074",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["source_formulas"]["returnRange"]["status"],result["whole"]),("different","different"))

    def test_acquisition_allowed_actions(self):
        doc=acquisition_sample()
        score=submit.evaluate("P0044",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((score["whole"],score["strict_result"]),("equivalent","correct"))
        row=next(r for r in doc["formulas"] if r["meaning"]=="第一阶段行动属于允许集合")
        row["expr"]=["true"]
        score=submit.evaluate("P0044",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((score["source_formulas"]["setX"]["status"],score["whole"]),("different","different"))

    def test_vector_membership_checks_axes_and_component_types(self):
        doc=acquisition_sample()
        row=next(r for r in doc["formulas"] if r["meaning"]=="第一阶段行动属于允许集合")
        row["expr"][3]="u"
        self.assertEqual(submit.validate("P0044",encoded(doc))["stage"],"invalid-submission")
        row["expr"][3]="x"
        row["expr"][4]=1
        self.assertEqual(submit.validate("P0044",encoded(doc))["stage"],"invalid-submission")

    def test_switched_line_upper_bound(self):
        doc=wildfire_sample()
        result=submit.evaluate("P0201",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"],result["whole"]),("correct","equivalent"))
        row=next(r for r in doc["formulas"] if r["meaning"]=="直流潮流方程的开关上界")
        le=row["expr"][3]
        le[1]=le[1][1]
        result=submit.evaluate("P0201",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["source_formulas"]["12g"]["status"],result["whole"]),("different","different"))

    def test_division_domain(self):
        for denominator in (0,["sub",["at","c"],["at","c"]]):
            doc = sample()
            obj = doc["formulas"][-1]
            obj["expr"]=["add",obj["expr"],["div",0,denominator]]
            result=submit.evaluate("P0210",encoded(doc),os.environ["LEAN_BIN"])
            self.assertEqual((result["strict_result"],result["whole"]),("unknown","unknown"))
            self.assertEqual(result["arithmetic_domain"]["unproved_formula_ids"],[obj["id"]])
        doc = sample()
        obj = doc["formulas"][-1]
        obj["expr"]=["add",obj["expr"],["ifProp",["lt",1,0],["div",0,0],0]]
        result=submit.evaluate("P0210",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"],result["whole"]),("correct","equivalent"))

    def test_rideshare_kernel(self):
        doc = rideshare_sample()
        result = submit.evaluate("P0115", encoded(doc), os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"],result["whole"]),("correct","equivalent"))
        for row in doc["formulas"]:
            if row["kind"] == "input":
                row["expr"] = ["true"]
        result = submit.evaluate("P0115", encoded(doc), os.environ["LEAN_BIN"])
        self.assertEqual((result["strict_result"],result["whole"]),("not-passed","different"))
        self.assertEqual(result["input_conditions"]["initial-sum"]["status"],"different")
        self.assertEqual(result["input_conditions"]["kernel"]["status"],"different")

    def test_drone_linearization(self):
        from whole.submit_drone_bases import drone_sample
        self.check_score("P0018", drone_sample)
        doc = drone_sample()
        facet = next(r for r in doc["formulas"] if r["meaning"] == "分配负载受门控上界限制")
        node = facet["expr"]
        while node[0] in ("all", "implies"):
            node = node[-1]
        node[2][2] = ["sub", node[2][2], 1]
        result = submit.evaluate("P0018", encoded(doc), os.environ["LEAN_BIN"])
        self.assertEqual(result["source_formulas"]["13f-gate"]["status"], "different")
        self.assertEqual((result["whole"], result["strict_result"]), ("different", "not-passed"))

    def test_gas_vector_cost(self):
        from whole.submit_gas import gas_sample
        doc = gas_sample()
        result = submit.evaluate("P0213", encoded(doc), os.environ["LEAN_BIN"])
        self.assertEqual((result["whole"],result["strict_result"]),("equivalent","correct"))
        self.assertTrue(all(row["status"]=="equivalent" for row in result["source_formulas"].values()))
        # Both arguments have the node axis; interchanging the actual pressure
        # and net supply must be detected by the objective proof.
        app=doc["formulas"][-1]["expr"][3]
        app[2][2],app[3][2]=app[3][2],app[2][2]
        result = submit.evaluate("P0213", encoded(doc), os.environ["LEAN_BIN"])
        self.assertEqual(result["source_formulas"]["objective"]["status"],"different")
        self.assertEqual((result["whole"],result["strict_result"]),("different","not-passed"))

    def test_vector_function_arguments(self):
        from whole.submit_gas import gas_sample
        doc = gas_sample()
        app = doc["formulas"][-1]["expr"][3]
        app[2][1]="arc"
        self.assertEqual(submit.validate("P0213", encoded(doc))["stage"],"invalid-submission")
        app[2]=["i","node",["at","flow","i"]]
        self.assertEqual(submit.validate("P0213", encoded(doc))["stage"],"invalid-submission")

    def test_guarded_witness_backtracking(self):
        from whole.submit_assortment import assortment_sample
        doc = assortment_sample()
        obj = doc["formulas"][-1]
        obj["expr"] = ["div",["rat",-1,1],["at","c"]]
        # The first bank entry has c=-1 and is outside both input domains.
        # The next point has c=1 and a feasible plan.
        result = submit.evaluate("P0095", encoded(doc), os.environ["LEAN_BIN"])
        self.assertEqual(result["source_formulas"]["objective"]["status"],"different")
        self.assertEqual((result["whole"],result["strict_result"]),("different","not-passed"))

    def test_ac_branch_flows(self):
        self.check_score("P0176", ac_sample)
        doc = ac_sample()
        # Retain all labels, bus voltages and the power objective while changing
        # only the submitted equation for the independent active branch flow.
        changed = next(r for r in doc["formulas"] if r["meaning"] == "支路有功潮流定义")
        changed["expr"] = ["all","line","edge",["eq",["at","active","line"],1]]
        result = submit.evaluate("P0176", encoded(doc), os.environ["LEAN_BIN"])
        self.assertEqual(result["source_formulas"]["p-flow"]["status"], "different")
        self.assertEqual(result["strict_result"], "not-passed")

    def test_required_semantics(self):
        doc = sample()
        doc["symbols"][0]["meaning"] = "数量"
        result = submit.evaluate("P0210", encoded(doc), None)
        self.assertEqual(result["stage"], "mapping-unresolved")
        self.assertEqual(result["submission_feedback"]["action"], "revise_mapping_text")

    def test_predicates_and_indices(self):
        doc = menu_sample()
        node = ["idxEq", "a", "b"]
        term = ["sum", "a", "D", ["sum", "b", "D", ["ifProp", node, 1, 0]]]
        doc["formulas"][-1]["expr"] = term
        self.assertEqual(submit.validate("P0111", encoded(doc))["stage"], "valid-syntax")
        term[3][2] = "O"
        self.assertEqual(submit.validate("P0111", encoded(doc))["stage"], "invalid-submission")
        term[3][2] = "D"
        node[2] = "unbound"
        self.assertEqual(submit.validate("P0111", encoded(doc))["stage"], "invalid-submission")

    def test_invalid_literal(self):
        doc = sample()
        for node in (["rat", 1, 0], ["rat", True, 1], ["rat", "by sorry", 1], ["lean", "by sorry"]):
            doc["formulas"][-1]["expr"] = node
            self.assertEqual(submit.validate("P0210", encoded(doc))["stage"], "invalid-submission")

    def test_explicit_decision_types(self):
        doc = menu_sample()
        for row in doc["formulas"]:
            if row["kind"] == "objective":
                row["expr"] = 0
            elif row["kind"] == "constraint":
                row["expr"] = ["true"]
        doc["symbols"][-1]["sort"] = "number"
        self.assertEqual(submit.evaluate("P0111", encoded(doc), None)["stage"], "mapping-unresolved")
        doc = robot_sample()
        next(s for s in doc["symbols"] if s["id"]=="trucks")["sort"]="number"
        self.assertEqual(submit.evaluate("P0347", encoded(doc), None)["stage"], "mapping-unresolved")

    def test_ragged_axis_owner(self):
        doc = robot_sample()
        doc["formulas"][0]["expr"] = ["all","z","zones",["all","w","zones",["allIn","r","robots","z",
                                       ["eq",["at","enabled","w","r"],["bool",True]]]]]
        self.assertEqual(submit.evaluate("P0347", encoded(doc), None)["stage"], "invalid-submission")

    def test_swapped_meanings(self):
        doc = sample()
        first, second = doc["formulas"][:2]
        first["meaning"], second["meaning"] = second["meaning"], first["meaning"]
        result=submit.evaluate("P0210", encoded(doc), os.environ["LEAN_BIN"])
        self.assertEqual((result["whole"],result["stage"]), ("equivalent","mapping-unresolved"))
        self.assertEqual(len(result["submission_feedback"]["issues"]),2)

    def test_witness_budget_is_not_a_proof(self):
        doc = sample()
        objective = doc["formulas"][-1]
        # All bank points have third-unit output zero; the departure from the
        # source occurs only at an interior output. Passing the bank is insufficient.
        surcharge = ["ifProp",["eq",["at","c"],["rat",1,5]],1,0]
        objective["expr"] = ["add",objective["expr"],surcharge]
        result = submit.evaluate("P0210",encoded(doc),os.environ["LEAN_BIN"])
        self.assertEqual((result["whole"],result["strict_result"]),("unknown","unknown"))
        self.assertEqual(result["source_formulas"]["objective"]["status"],"unknown")
        self.assertLessEqual(result["counterexample_search"]["selected_points"],3)


if __name__ == "__main__":
    unittest.main()
