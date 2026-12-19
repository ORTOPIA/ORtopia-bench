"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['cc53c63be6b63425cb9779dd399936ed81dc3482b128f4d91b73f5dee7d2e2e9', '7e04899e2a4ab8752044ffbdd48018ce3aa3af39114f1388fef12d5eb454deaf', 'b5d75f14795e343f81c624b37573dab7b5b2d3e317f128874041f5ac9064b281'], 'medium': ['61214a89096350663f674f8b3b87dc7f47f20d4dd959ae352141a93904e31f57', '0cfb531bee95ba21f3baa1e1401ac72da4e5927000c21610a825dfff0959a500', '4c039b07a62939301e555a2ac377abbf0051387701a271191e75a7d93eb88c37']}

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
