"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'medium': ['e4a613d84aeb29a51391398c007ffdca1d90f2a56dc98e420c99cb5c6b3da9ab', '4fab6bbe70aebf00aa7ae0bef2925b30d200b7a69b4eee842bc0b0d9c8a59f91', 'f96d1c1e79ca04b6f156bb7f0a7e5f1c91398fa3a093013f3174a59c7d4c6324']}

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
