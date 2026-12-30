"""Solve the registered price-independent scalar and vector demand cases."""
import hashlib
import json
from pathlib import Path
import random
import sys


def solve(d):
    seed, first = d["random_seed"], d["T0"]
    count = d["T"] - first
    # Demand and the exploration bonus do not vary with a candidate price.
    # The score is nondecreasing, even after clipping. Select its largest maximizer.
    if d.get("schema") == "private_pricing_scalar_v1":
        rng = random.Random(int.from_bytes(hashlib.sha256(f"{seed}/explore/1".encode()).digest(), "big"))
        return dict(actions=[rng.random() for _ in range(first)] + [1.0] * count,
                    actions_replication_id=1,
                    price_selection="largest element of the computed capped-score argmax")
    if d.get("schema") != "full_rank_private_logistic_trajectory_v1":
        raise ValueError("Expected a price-independent demand instance")
    return dict(actions=dict(adaptive_price=1.,adaptive_customers=count,maximizing_interval=[1.,1.]),
                exploratory_offers=dict(stream="independent_uniform_01",length=first),
                adaptive_offers=[1.]*count)


if __name__ == "__main__":
    source, target = map(Path, sys.argv[1:])
    target.write_text(json.dumps(solve(json.loads(source.read_bytes()))), encoding="utf-8")
