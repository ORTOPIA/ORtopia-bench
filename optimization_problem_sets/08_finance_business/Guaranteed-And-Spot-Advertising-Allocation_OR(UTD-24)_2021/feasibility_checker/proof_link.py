"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'medium': ['e4c9e0a499e4c9506b182f18e7fffc3416d8b68fdcb71f6052719688ce8eb756', '01288e1aa9d7d421bb8d1ed665f9247852974418475e77502befe20fdf0ba998', '92c5ba019444f9cab28b5a29ffc5de3ba9ae3289e9eb413d47a5bfc4fe927d1f']}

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
