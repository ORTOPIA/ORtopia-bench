"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['0d76fa317149753a9cf774e63c7f3cec6affa2c778f9c7b7889d4604be0abb6a', '65716f9bd08a8ca7a4aed045695ed22986b4891150a8cf37d51e2e7488b97c2c', 'bec02db9379ba46ab827a2ead81d69105e961fe35729f3fe1126b2e2ce0a1ff1'], 'medium': ['6eaf197d11ee5eb0e9eb956586c0877d5e4d7a4207c6c2b43437bf7f0b4e3294', '9dfb02be6e1bcf2ee3f1529ae996b8a92fe29b4adbffbd162b57f5aae20e32e9', 'f55eb52b3e7eefcd809e16a87b81ce866a9cc14fd930458ef7d50d0f0cf2d717']}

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
