import hashlib

import json

import math

from pathlib import Path



CASES = [f"{tier}_{n:02d}" for tier, count in (("small", 3), ("medium", 4), ("large", 3)) for n in range(1, count+1)]

LIMIT = {"small": 100, "medium": 10000, "large": 1000000}

def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def generate(n, case, folder):
    source = folder / "base_instance.json"
    receipt = folder / "base_reference.json"
    original, solution = read(source), read(receipt)
    original_check = solution["independent_verification"]
    if not original_check["passed"] or solution["instance_sha256"] != digest(source):
        raise ValueError("registered original certificate or digest")
    idx = CASES.index(case)
    limit = LIMIT[case.split("_")[0]]
    inputs = {"id": case, "paper": n, "threshold": limit, "base_instance": original,
              "base_sha256": digest(source), "base_receipt_sha256": digest(receipt),
              "seed": 210329 + idx*511 + int(n)*101}
    if n == "05":
        m=original["parameters"]["job_type_count"]
        inputs.update(holding_multipliers=[1.75,0.875,1.25] if case=="small_01" else [1.]*m,
                      physical_clock_multiplier=1.25 if case=="small_01" else 1.,
                      target_spatial_nodes=[18,22,30,105,130,160,190,1600,1800,1900][idx])
    elif n == "06":
        c = solution["supplement"]["sequence_certificate"]
        for key in ("drifts", "variances", "workload_cost_multiplier"):
            inputs[key] = c[key]
        inputs.update(steps=[15, 17, 20, 145, 150, 155, 160, 1415, 1450, 1500][idx],
                      spacing=[0.48,0.46,0.44,0.27,0.26,0.25,0.24,0.14,0.135,0.13][idx])
    elif n == "07":
        d = original["scale"]["workload"]
        depth = 1
        while d*(2**(depth+1)-2) < limit:
            depth += 1
        inputs.update(steps=depth, dt=(4+idx/8)/depth)
    elif n=="08":
        m=original["parameters"]["m"]
        shape=[3]*m
        while math.prod(shape)<max(10,limit//12):
            axis=shape.index(min(shape))
            shape[axis]+=2
        inputs.update(shape=shape, spacing=[0.5,0.55,0.5,0.45,0.5,0.45,0.425,0.4,0.375,0.35][idx])
    return inputs
