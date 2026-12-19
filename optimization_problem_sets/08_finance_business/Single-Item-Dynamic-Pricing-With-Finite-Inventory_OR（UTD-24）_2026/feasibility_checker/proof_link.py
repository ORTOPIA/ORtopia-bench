"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'medium': ['88b56cc42c8591f8eda8d75520f35b061f3b633bf118158e274b06f04065a8f3', 'fb53f46bd2d5a777307776145ac0927d6f22b6f1401d99e0f224728f9e8048c7', '414d7847a654adf8cbffe9ad7ea5aa83d355237412fc887c7a31fe435fc417bb']}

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
