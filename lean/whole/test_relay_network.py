"""Public formula/meaning scoring of P0164, including a disconnected demand."""
import json
import os
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "evaluation/meaning_pilot"))
import judge
from whole.submit_relay_network import relay_sample
from whole.test_only_registered import assert_graph


def grade(doc):
    return judge.evaluate_strict("P0164", json.dumps(doc, ensure_ascii=False).encode(), os.environ["LEAN_BIN"])


class RelayNetworkTests(unittest.TestCase):
    def test_arc_coordinates_can_be_transposed(self):
        doc = relay_sample()
        symbol = next(s for s in doc["symbols"] if s["id"] == "used")
        symbol.update(id="segment", axes=["arcs","stations","hubs"])

        def transpose(term):
            if not isinstance(term, list):
                return term
            if term[:2] == ["at","used"]:
                return ["at","segment",*reversed(term[2:])]
            return [transpose(child) for child in term]

        for row in doc["formulas"]:
            row["expr"] = transpose(row["expr"])
        doc["formulas"].reverse()
        result = grade(doc)
        assert_graph(self, result, "equivalent")

    def test_uncovered_demand(self):
        doc = relay_sample()
        next(row for row in doc["formulas"] if row["id"]=="coverage")["expr"] = ["true"]
        result = grade(doc)
        assert_graph(self, result, "different")

    def test_removing_site_count_from_objective(self):
        doc = relay_sample()
        objective = next(row for row in doc["formulas"] if row["kind"]=="objective")
        objective["expr"] = objective["expr"][1]
        result = grade(doc)
        assert_graph(self, result, "different")


if __name__ == "__main__":
    unittest.main()
