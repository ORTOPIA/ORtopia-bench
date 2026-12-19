"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['aa68abb9fee826b051d1456654696c277630b3a12f540f2c6285760d17621287', 'b5c9d56398a21c0c82757873778e30fc61b85d121537a810dde03a68614e0162', '000ec3c6fa1cc0dc9830bc23dd7b946df389d3f072dce0fb6b8da7907a555b54'], 'medium': ['1c458a1a11bc2c926179b838b48a65c50671f6a4c9d379ccedc9a02d0f91aab6', '1c776aa3540e0e1be4b9a727fafe41c307940265347cbd1f2e8d8c95773dc077', 'c78be013337cea5d0109470d2d361521113db467ff11a6dc7ede90e3f92d7cf3']}

def reconcile(pid, tier, fingerprint, packet, path):
    required = BINDINGS.get(tier)
    if required is None or fingerprint != required[0]:
        raise ValueError("No published certificate binding for this input")
    encoded = json.dumps(packet, sort_keys=True, allow_nan=False, separators=(",",":")).encode()
    if hashlib.sha256(encoded).hexdigest() != required[1]:
        raise ValueError("This decision differs from the abbreviated certificate. Submit the complete new candidate instead.")
    if hashlib.sha256(path.read_bytes()).hexdigest() != required[2]:
        raise ValueError("Unexpected certificate file")
    return path
