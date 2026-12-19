"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['d981ef8883790524675c2abe52e4208fe35bea2990a24997df4097826fc4be80', '37a8b1f474b5ff0a17f58069959053204b2afb2555a859d6e5e732049b5d110f', 'd4162637b952c907734be7bd5b7a0fb0dc16cd8f995b5820cca2779fcb8b4d6a'], 'medium': ['e2630a35c8e4b4138dd7050a5f286312e55c2f9ca8dc3fc98eadf8e62392b0f3', '421a2750cda55d3c7eb576b27532629e18ec8a8e01632097b8c2f3c300fbe377', '4a31dfa1f0f0812d641529481f087476edd0e38e1568c149bb426ed5a33dfdab']}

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
