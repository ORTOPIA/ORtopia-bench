"""Exercise the public evaluator with renamed coordinates and changed mathematics."""
import copy
import json
import os
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "evaluation/meaning_pilot"))
import judge
from whole.tables import specs
from whole.test_only_registered import assert_graph


def renamed(model):
    doc = copy.deepcopy(model)
    axes = {a: f"A{i}" for i, a in enumerate(doc["axes"])}
    names = {s["id"]: f"v{i}" for i, s in enumerate(doc["symbols"])}
    permutations = {}
    doc["axes"] = {axes[a]: meaning for a, meaning in doc["axes"].items()}
    for symbol in doc["symbols"]:
        old_axes = symbol["axes"]
        groups = list(dict.fromkeys(reversed(old_axes)))
        perm = [i for a in groups for i, value in enumerate(old_axes) if value == a]
        permutations[symbol["id"]] = perm
        symbol["id"] = names[symbol["id"]]
        symbol["axes"] = [axes[old_axes[i]] for i in perm]

    def rewrite(expr, env):
        if not isinstance(expr, list):
            return expr
        op, *args = expr
        if op == "at":
            return [op, names[args[0]], *(env[args[i+1]] for i in permutations[args[0]])]
        if op in ("idxEq", "indexValue"):
            return [op, *(env[v] for v in args)]
        if op in ("all", "sum", "some"):
            v, axis, body = args
            local = f"b{len(env)}"
            return [op, local, axes[axis], rewrite(body, {**env, v: local})]
        return [op, *(rewrite(a, env) for a in args)]

    for i, row in enumerate(reversed(doc["formulas"])):
        row["id"] = f"f{i}"
        row["expr"] = rewrite(row["expr"], {})
    doc["formulas"].reverse()
    return doc


class PublicTableTests(unittest.TestCase):
    def check_problem(self, pid):
        model = next(s["model"] for k, _, s in specs() if k == pid)
        doc = renamed(model)

        def grade():
            return judge.evaluate_strict(pid, json.dumps(doc).encode(), os.environ.get("LEAN_BIN"))

        result = grade()
        assert_graph(self, result, "equivalent")
        self.assertEqual(set(result["mapping"]["axes"]), set(doc["axes"]))
        self.assertEqual(set(result["mapping"]["symbols"]), {s["id"] for s in doc["symbols"]})
        obj = next(r for r in doc["formulas"] if r["kind"] == "objective")
        obj["expr"] = ["add", obj["expr"], 1]
        result = grade()
        assert_graph(self, result, "different")

    def test_bus(self):
        self.check_problem("P0274")

    def test_facility(self):
        self.check_problem("P0414")

    def test_cycling(self):
        self.check_problem("P0429")

    def test_rail_freight(self):
        self.check_problem("P0353")

    def test_electric_delivery(self):
        self.check_problem("P0363")

    def test_electric_delivery_can_lose_energy_on_a_zero_length_trip(self):
        doc = next(s["model"] for k, _, s in specs() if k == "P0363")
        conservation = next(row for row in doc["formulas"] if row["id"] == "energyExact")
        # Retain the row's text, the original one-sided bound and every other constraint.
        conservation["expr"] = ["true"]
        result = judge.evaluate_strict("P0363", json.dumps(doc).encode(), os.environ.get("LEAN_BIN"))
        assert_graph(self, result, "different")


if __name__ == "__main__":
    unittest.main()
