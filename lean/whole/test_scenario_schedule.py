"""Public AST controls for scheduling on a finite set of integer clock times."""
import json
import os
import sys
import unittest
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1] / "evaluation/meaning_pilot"))
import judge
from whole.submit_scenario_schedule import schedule_sample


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
        self.assertEqual((score["strict_result"],score["whole"]),("correct","equivalent"),score)

    def test_zero_processing_time(self):
        doc = schedule_sample()
        term = doc["formulas"][0]["expr"]
        while term[0] == "all":
            term = term[-1]
        self.assertEqual(term[0],"lt")
        term[0] = "le"
        score = grade(doc)
        self.assertEqual(score["input_conditions"]["dur"]["status"],"different",score)
        self.assertEqual(score["whole"],"different",score)

if __name__ == "__main__":
    unittest.main()
