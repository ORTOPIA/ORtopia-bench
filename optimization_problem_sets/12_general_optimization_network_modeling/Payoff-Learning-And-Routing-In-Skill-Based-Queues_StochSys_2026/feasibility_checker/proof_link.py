"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['30f41282e39fad4c25de693c1f05dc121d4e5bc145b7d96b3fa097b754417613', '4252c4369fdc484d5985ad9200e42f1ddd5953626fcc4944fca45ddc75087d74', '33f5a0989b619eedc6af7ade7cbaa1541c9efc9cc6fa284ad5671f614d11c9dc'], 'medium': ['c79c3292e2436ef26b193e4438e5f955d009540189e9f029847dab41f9737c14', '5ac0f7aa4f1dfabe8082e71ca2182056c8f709a2f875717cfe51df0f5ee29daa', 'cbd7430054d28cd34e3e24bfc27da829c60f107feaf8d3d049ee200c18e25212']}

def reconcile(pid, tier, fingerprint, packet, path):
    required = BINDINGS.get(tier)
    if required is None or fingerprint != required[0]:
        raise ValueError("No published certificate binding for this input")
    payload = {key: value for key, value in packet.items() if key != "benchmark"}
    encoded = json.dumps(payload, sort_keys=True, allow_nan=False, separators=(",",":")).encode()
    if hashlib.sha256(encoded).hexdigest() != required[1]:
        raise ValueError("This decision differs from the abbreviated certificate. Submit the complete new candidate instead.")
    if hashlib.sha256(path.read_bytes()).hexdigest() != required[2]:
        raise ValueError("Unexpected certificate file")
    return path
