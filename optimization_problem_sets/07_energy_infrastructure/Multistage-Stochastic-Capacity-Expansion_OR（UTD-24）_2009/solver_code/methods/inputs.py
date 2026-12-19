"""Generate complete, implicitly indexed general MP instances on a branching scenario tree."""
import argparse
import hashlib
import json
from pathlib import Path
import random

TIERS = (("small", 5, 3), ("medium", 10, 4), ("large", 16, 3))


def make(size, depth, ordinal, seed):
    rng = random.Random(seed)
    levels = []
    for stage in range(1, depth + 1):
        count = 1 << (stage - 1)
        if stage == 1:
            demand = [rng.randrange(1, 3)]
        else:
            # Sibling forecasts share their parent's demand; one branch sees the larger innovation.
            demand = []
            for prior in levels[-1]["demand"]:
                increases = [rng.choice((0, 0, 1)), rng.choice((1, 2))]
                rng.shuffle(increases)
                demand.extend(prior + increment for increment in increases)
        cheap = [rng.randint(1, 4) for _ in range(count)]
        fallback = [c + rng.randint(2, 9) for c in cheap]
        expansion = [rng.randint(2, 19) for _ in range(count)]
        levels.append(dict(demand=demand, productive_cost=cheap, fallback_cost=fallback,
                           expansion_cost=expansion))
    n = (1 << depth) - 1
    columns = sum((1 << (t - 1)) * (1 << t) for t in range(1, depth + 1))
    links = sum(t * (1 << (t - 1)) for t in range(1, depth + 1))
    return dict(schema="complete-branching-multiple-expansion-MP-v1", instance_id=f"{size}_{ordinal:02d}",
                size=size, seed=seed, stages=depth, levels=levels,
                tree="Heap labels start at 1. Each interior node n has two equiprobable children 2n and 2n+1.",
                facility="One expandable facility. Each authorized expansion supplies one unit at its node and every descendant. Initial capacity is zero.",
                operating_set="Nonnegative continuous productive and fallback quantities sum to node demand. Only productive service uses the expansion capacity.",
                columns="At depth t, all 2^t binary path request words are feasible. Encode requests root first as a binary integer j from 0 to 2^t-1 (source index j+1).",
                size_counts=dict(grants=n, selectors=columns, binary_variables=n+columns,
                                 ancestor_link_rows=links, selection_rows=n, structural_constraints=links+n))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", required=True, type=Path)
    parser.add_argument("--seed", type=int, default=20261130)
    args = parser.parse_args()
    serial = 0
    for size, depth, quantity in TIERS:
        for ordinal in range(1, quantity+1):
            item = make(size, depth, ordinal, args.seed + serial)
            serial += 1
            folder = args.output_dir / size
            folder.mkdir(parents=True, exist_ok=True)
            target = folder / (item["instance_id"] + ".json")
            data = json.dumps(item, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
            pending = target.with_suffix(".tmp")
            pending.write_bytes(data)
            pending.replace(target)
            print(item["instance_id"], item["size_counts"]["binary_variables"],
                  item["size_counts"]["structural_constraints"], hashlib.sha256(data).hexdigest(), flush=True)


if __name__ == "__main__":
    main()
