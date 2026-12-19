"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['eff6b353e6f2e85a37ce438fcec7808e12c7cda594e2c60a21e1c6b8e6b33a48', '02bb8e8ce85a329c2bf485a9279a9a01968382a332c3736b8c969e44d3702f29', 'cfc4b4a154f8afd244bf9b455ee6f9b09f3499fb4afa85c321424a90a65eee9c'], 'medium': ['5427cbcd73e04dcf27175343c7b6d4045ccd474922fd965ef5885247d845258f', '50d786f549b9b015a4733554b840fa8a524dce43061c1599ae2d77440f909f3c', '31d6591946afdda988a1d02cbc3d9847878acb4d7248ddd9bcbe394846dd3426']}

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
