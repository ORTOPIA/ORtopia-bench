"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['651e003a8bc0d884fd6ec8e45f0505b21fa57bdf913b836c74ec9bf8bf2cb1c0', '7d30685237b240b0d797fd9f33a5c0c3e6b58d50636977df6af0c12f3e6402e7', '411c3eb2fe01ee0067b92dcce6a3726a7c35ce46277d95e652cc14366271fa66'], 'medium': ['e6730a266e12ba0039882cbcd3b336727287aa0d3b4e0aa7301818b5443db9ea', 'd491000740d476d2738c3d0ee56099318f94b7a47ea6f139c7a456bc8db65800', 'fb6191ab82820146125a117fdbd8b7ef3acc3e08c35cc8229ecc0e13a9fc22e2']}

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
