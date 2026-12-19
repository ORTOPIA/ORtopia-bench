"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['7f8700a74c9d0b2629a49ef64dd3ded1e05e97c7b22ec79b9a02443b5dd65877', '1138c6adbe107b69dbdb85096c93f2fabfaadf1b50c76cc0d189d7b50b2ce7dc', 'e1d4d82ad40ce53d2055114f0bacc09391bb800b6110c00065efacc026b7e7bd'], 'medium': ['ec10c16fd761b2535409156e43185f2bb4a9331ceac84116bd6a7fc3327a09ef', '3c83b085fbe8fcba94d61cba010e10e24539d5ccf66010029cc2be3a83f4801a', '03e9c7abdde1ff55a3ba8b2b5892cea9f32ea59bb14b7c807c1fb8a08619e808']}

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
