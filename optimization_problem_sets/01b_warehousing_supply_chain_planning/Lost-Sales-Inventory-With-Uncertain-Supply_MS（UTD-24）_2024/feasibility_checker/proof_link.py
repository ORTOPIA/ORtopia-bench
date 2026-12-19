"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['e7bf110c502876e0a58fcb3ed376861fd80d466b548a9e3f228524d78c2824ca', 'd4f9de088b491254122594a4e53dab39c1f79c545dd58a41efb6c0c2ebc91448', '38db50be823fc8fd9f12838f5372ffa9d47173a7c66bab59372020eddf6c1983'], 'medium': ['eee63dd4cf41e3f6f0738f07168de6e0593ed6a6bed9817dae0abbb3ac5142ee', '9e67100e6c6473a3e79e85b27b3a24c4c05c002be4a06255872f2d70bbf03433', 'c3adef7b57dfd62adbd4da95e2e639ac05763a4ee34301d718278334879f5ff5']}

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
