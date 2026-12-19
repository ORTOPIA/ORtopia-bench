"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'medium': ['488fa4fd77ca14c841c4905f6cd76944ffebfe4d8bae23c9fbd8c6183ecc9330', 'ffe644c30eaadf05e22f923fae3602db33acdda330aeafe71c2454c5bfee7811', '157e73bce773b020e76a69cc61f39b6bce1ec4187131ce91ca88fef0bdadc147']}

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
