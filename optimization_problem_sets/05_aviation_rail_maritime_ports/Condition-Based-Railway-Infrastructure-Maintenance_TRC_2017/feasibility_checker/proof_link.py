"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['660681b33a3a0e556faa1e8ff519b0083b9c65cd93c47f685ac92c0403be7a56', '5e6b8acaa41a6b1a89040cddbbc857246d771422a6853a611c1bf528d608c965', '29a7ba034d8084e73d6141479a040f7ba443f81f2530b9ebf43409efa6d02d2f'], 'medium': ['dde6ac1e67b5fc9728bf020d2a6a0535f0b9badab89eb011cf0b731b9bfd3d0c', '9d52a3810fc3ee59fde3ceacb6824b08cd18e1013cab60e4f31463987ef5d4df', 'e1097ff19969e00a1b3670c87ef60eb22598815060ec11ff06804d23b3c1fcf6']}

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
