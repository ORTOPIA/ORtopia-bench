"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['6ef027938f684fb807b9b6bb672fe449ecd8affb467411888eaa41e0e11fea79', '977f8cba85d50c74809d6155629a7c9c06eb2db2d4acec1f42e5c58dd522b031', 'e1d4d82ad40ce53d2055114f0bacc09391bb800b6110c00065efacc026b7e7bd'], 'medium': ['ec10c16fd761b2535409156e43185f2bb4a9331ceac84116bd6a7fc3327a09ef', '3c83b085fbe8fcba94d61cba010e10e24539d5ccf66010029cc2be3a83f4801a', '03e9c7abdde1ff55a3ba8b2b5892cea9f32ea59bb14b7c807c1fb8a08619e808']}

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
