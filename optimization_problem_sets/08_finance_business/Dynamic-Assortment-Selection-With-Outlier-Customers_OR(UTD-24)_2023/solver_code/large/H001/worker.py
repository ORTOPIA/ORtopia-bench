"""Public fixed pilot for H001. The evaluator alone observes the private environments."""
import argparse
import sys
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def public_policy(d):
    if (d["case"], d["item_count"], d["periods"], d["capacity"]) != ("H001", 9, 1000063, 3):
        raise ValueError("Expected P0469 H001")
    # Fixed pilot counts in product order, followed by the empirical MNL assortment.
    return dict(samples=[8333, 7947, 6703, 10356, 7308, 5836, 7209, 7011, 6830],
                deviation_tick=119)


def certificate_floor(d):
    """Evaluator only. Bound the score of every admissible pilot from below."""
    r = d["revenue_thousandths"]
    n, k = len(r), d["capacity"]
    menus = [s for size in range(k + 1) for s in combinations(range(n), size)]
    threshold = 2 * (2 * d["contamination_budget"] + 1)
    delta = F(0)
    for v in d["utility_thousandths_private"]:
        def reward(menu):
            return F(sum(r[i] * v[i] for i in menu), 1000 * (1000 + sum(v[i] for i in menu)))
        delta = max(delta, max(map(reward, menus)) - max(reward((i,)) for i in range(n)))
    # At least threshold samples give that many singleton losses. Otherwise
    # at most one product has >2B samples, and all other lower confidence
    # endpoints vanish. A singleton is then plausible even for the best
    # menu, so the certificate charges at least delta per remaining period.
    return min(d["periods"], threshold) * delta


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--instance", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    argv = sys.argv[1:]
    if len(argv) == 2 and all(not arg.startswith("-") for arg in argv):
        argv = ["--instance", argv[0], "--output", argv[1]]
    args = parser.parse_args(argv)
    policy = public_policy(json.loads(args.instance.read_bytes()))
    args.output.write_text(json.dumps({"decisions": policy}) + "\n", encoding="utf8")
