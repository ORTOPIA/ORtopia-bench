import hashlib

import json

import math

import numpy as np

from scipy.stats import t as student_t

TEST_PATHS = 64

def convert(value):
    if isinstance(value, np.ndarray):
        return value.tolist()
    if isinstance(value, np.generic):
        return value.item()
    raise TypeError(f"Unsupported JSON value {type(value)}")

def encode(value):
    return json.dumps(value, ensure_ascii=False, allow_nan=False, sort_keys=True, separators=(",", ":"), default=convert).encode()

def content_hash(raw):
    return hashlib.sha256(raw).hexdigest()

def require(condition, message):
    if not condition:
        raise ValueError(message)

def moments(data):
    a = np.asarray(data, dtype=float)
    require(a.shape == (TEST_PATHS,) and np.isfinite(a).all(), "Invalid replication totals")
    mean = math.fsum(a) / len(a)
    sd = math.sqrt(math.fsum((x-mean)**2 for x in a) / (len(a)-1))
    se = sd / math.sqrt(len(a))
    margin = float(student_t.ppf(.975, len(a)-1)) * se
    return {"n": len(a), "mean": mean, "sd": sd, "se": se, "ci95": [mean-margin, mean+margin]}
