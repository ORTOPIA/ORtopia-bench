"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['9c81448ba63d4da5aa6f5b943a107c827d6efa26d33c5a95e926a6bec1b51c83', '34ec7f1cac23c4ae31ba1ed97f4c5d4ead9529dc3869ef1b42e0516b9a20c8b8', '6f918a52339453d621629401058287d956ab05c6262b7be18a512520e042355a'], 'medium': ['b188e4717376b243f956ccb85361acb2a57206ea43c1d170187f2c37c98d6620', '11cfc17367c266c3f8b71764b43cad87f77d632ba59069236ad537dae9ce6d7b', '36f7beb997a1adaeab92ef22778076e8cfd0acc30a704e11d4328b113f9ba7b4']}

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
