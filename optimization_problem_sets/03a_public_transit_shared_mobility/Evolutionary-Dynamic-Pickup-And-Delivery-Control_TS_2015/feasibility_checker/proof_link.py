"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['54e70da4cd9ac76f156dcfb852aa78c2a7ecf37330701ed081bf61f442b5b9f4', 'c5fb7ca90709d39f564386e63e5824eecaf6d3f6608b449c99fef483b3f17703', 'be14641dd4fe8e6363c8ad1e592ec35cf60c8d6b3fccaeea2165ad05cb0cc642'], 'medium': ['3b5da1595ce2b4a20e4934660c50e7c8f2740510e9d165ffd31aec529b894e7b', '59bb78aca17aab1742d346e074da40ad199ca09f2c31446b7b227caeb2886d16', 'eb7599e2e7f3c7ca9d2267c34c57971201a89290ec2d5a38be9d28476c4ca294']}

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
