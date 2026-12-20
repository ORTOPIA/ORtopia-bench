"""Public AST controls for scheduling on a finite set of integer clock times."""
import json
import os
import sys
import unittest
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1] / "evaluation/meaning_pilot"))
import judge
from whole.submit_scenario_schedule import schedule_sample
from whole.test_only_registered import assert_graph


def grade(doc):
    return judge.evaluate_strict("P0079",json.dumps(doc,ensure_ascii=False).encode(),os.environ["LEAN_BIN"])


class ScenarioScheduleTests(unittest.TestCase):
    def test_renamed_transposed_starts(self):
        doc = schedule_sample()
        symbol = next(s for s in doc["symbols"] if s["id"] == "start")
        symbol["id"] = "launch"
        symbol["axes"] = ["scenario","moment","job","machine"]
        def rename(node):
            if isinstance(node,list):
                if node[:2] == ["at","start"]:
                    return ["at","launch",*reversed(node[2:])]
                return [rename(c) for c in node]
            return node
        for row in doc["formulas"]:
            row["expr"] = rename(row["expr"])
        doc["formulas"].reverse()
        score = grade(doc)
        assert_graph(self, score, "equivalent")

    def test_zero_processing_time(self):
        doc = schedule_sample()
        self.assertEqual(doc["formulas"][0]["kind"], "input")
        term = doc["formulas"][0]["expr"]
        while term[0] == "all":
            term = term[-1]
        self.assertEqual(term[0],"lt")
        term[0] = "le"
        score = grade(doc)
        assert_graph(self, score, "equivalent")

if __name__ == "__main__":
    unittest.main()
