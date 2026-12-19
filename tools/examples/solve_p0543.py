"""Exhaustive sign enumeration for P0543 small/I001. Usage: solver.py INSTANCE_JSON OUTPUT_JSON."""
from itertools import product
import json
from pathlib import Path
import sys

import numpy as np


def solve(instance):
    g, w = instance["groups"], instance["block"]
    if instance["id"] != "small_01" or g > 16:
        raise ValueError("This example targets P0543 small/I001 only")
    # Reconstruct the public instance in the order specified by its generator.
    rng = np.random.Generator(np.random.PCG64(instance["seed"]))
    offset = instance["offset"]
    magnitude = rng.integers(1, 5 + offset % 5, (g, w), dtype=np.int64)
    edge = 2 * rng.integers(0, 2, (g, w - 1), dtype=np.int64) - 1
    cost = rng.integers(1, 50 + offset, g, dtype=np.int64)
    cost *= 2 * rng.integers(0, 2, g, dtype=np.int64) - 1
    diagonal = rng.integers(-4, 6, (g, w), dtype=np.int64)

    # X = v vᵀ. Diagonals fix magnitudes and the measured products fix relative
    # signs along a block. Flipping every block leaves the matrix unchanged.
    v = magnitude.copy()
    v[:, 1:] *= np.cumprod(edge, axis=1)
    constant = int(np.sum(diagonal * v**2))
    best = None
    for tail in product((1, -1), repeat=g - 1):
        signs = np.array((1, *tail), dtype=np.int64)
        signed = v * signs[:, None]
        value = constant + int(np.sum(cost * signed[:, -1] * np.roll(signed[:, 0], -1)))
        if best is None or value < best:
            best = value
            bits = np.packbits(signs < 0, bitorder="big").tobytes().hex()
    return {"value": best, "sense": "min", "claim": "original_optimal",
            "lower_bound": best, "upper_bound": best, "witness": {"negative_group_signs_hex": bits}}


if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1]).read_bytes())
    Path(sys.argv[2]).write_text(json.dumps(solve(data)), encoding="utf8")
