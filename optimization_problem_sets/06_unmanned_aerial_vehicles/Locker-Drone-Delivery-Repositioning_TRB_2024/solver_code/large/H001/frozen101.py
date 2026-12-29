"""Read the public P0408 input and export the checked schedule as a solver submission."""
import argparse
import base64
import hashlib
import io
import json
from pathlib import Path

import numpy as np


def load():
    root = Path(__file__).resolve().parents[3]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", nargs="?", type=Path,
                        default=root / "data_instances/large/H001/instance.json")
    parser.add_argument("solution", nargs="?", type=Path, default=Path("solution.json"))
    args = parser.parse_args()
    data = json.loads(args.instance.read_bytes())
    if data["problem"] != "P0408" or data["depots"] != [0] or data["initial_drones"] != 2:
        raise ValueError("Expected the two-drone locker graph with depot zero")
    archive = args.instance.with_name("data.npz").read_bytes()
    if hashlib.sha256(archive).hexdigest() != data["array_sha256"]:
        raise ValueError("Array checksum mismatch")
    with np.load(io.BytesIO(archive), allow_pickle=False) as arrays:
        return data, dict(arrays), args.solution


def save(output, schedule, metres):
    buf = io.BytesIO()
    np.savez_compressed(buf, **schedule)
    result = {"objective": metres / 1000, "npz_base64": base64.b64encode(buf.getvalue()).decode("ascii")}
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("x", encoding="utf8") as f:
        json.dump(result, f, allow_nan=False)
