"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['9312e57198daa2452f5ab3ef1775087e761270b07725f234e3fcbbabb83d9be5', '9ca30ae495797ad74d8e5d70a501b325b96e62fb9cbf224ad5f665fe90b9832a', 'ca2160c2c02cd609c9725dce19d45548b8e59c2d1362abb48ae08ac81a98eb22'], 'medium': ['7ed4f00b4d3238e15ecc1f42b1a95442f30cff257e910c573ba034a959775bd7', '00588ac6db7a7535ece2030e45db57e09b29844f1f2bfbb30eea753bb6184d00', 'db529a795c19f9c2eb880f66693290fb0b112b1bfff2488c481445615426a1a1']}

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
