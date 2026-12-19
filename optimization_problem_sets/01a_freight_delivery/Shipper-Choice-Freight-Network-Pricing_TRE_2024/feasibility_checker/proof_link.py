"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'medium': ['e8f67fb6ed62e318b1239e14609eb482dcafe94ae2bbe037de4abc7d2f39f3d9', 'f9c7685e5faa4bd63dfe867b74ca016f9fd5a4e6000103a34937f8048d3c2d8f', '43e8a1be2bcc1e187a6ffd7dcd639edc8bb538535cc79c349ec725a2ad469478']}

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
