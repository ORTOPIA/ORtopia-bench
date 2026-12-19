"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['f41145745851070628ce075b401853749f40f5a79992c411c7b546f18a031925', '3d42c27713153f0c785e4b405b01c65df4ce27e55b8bd969c803156eef1882b7', '4dbee3637d387df79769b189fda9e4fd3380ca229c643a98235ba0e12e0ccf66'], 'medium': ['9be71562a050c780c5245fbe47571e837ae662d349625859c0ae0529bfc73c79', '259059ba5dc0dfed41db341582e376c4950bf01cef1a4a39265dc89946b8418e', '0390bd7b67c77c9ce071ff2e30513f246a3820947bc96977774e93745cd182b6']}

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
