"""Shared infrastructure. Read the original problem folders from the repository index."""

from pathlib import Path
import hashlib
import importlib.util
import json
import sys
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O. Mathematical validation requires assertions.")

HERE = Path(__file__).resolve().parent

ROOT = HERE.parents[1]

CATALOG = json.loads((HERE.parent / "generators" / "problem_index.json").read_bytes())

TIERS = ("small", "medium", "large")


def folder(k):
    return ROOT / CATALOG[f"P{k:04}"]


def source(k, name="generator.py"):
    path = folder(k) / name
    if str(path.parent) not in sys.path:
        sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(f"original{k}_{path.stem}", path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def encode(x):
    if isinstance(x, np.ndarray):
        return x.tolist()
    if isinstance(x, np.generic):
        return x.item()
    raise TypeError(type(x))


def blob(obj):
    return (
        json.dumps(
            obj, allow_nan=False, sort_keys=True, ensure_ascii=False, default=encode, indent=2
        )
        + "\n"
    ).encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()
