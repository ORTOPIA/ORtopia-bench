"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['456bd50ad4a27c49b7ad5c03c38316a9a4b996ea3998ea3311422ace3daaffe8', '0864f565f27a16def4116372ba95abe15f3d3985a87402e47c10dc8ebab3b273', 'd5813b30800afae4f88f00dfa5ba4af632ee354e6c3a5938d405d1e8fade7efd'], 'medium': ['7db97345a449c62cecc6c52c3b4031c0422af0b333e30b65f204f0fab7e6cebf', '51f481d9d9cce17a043e054011463de11c148e125d57e8e10833ad9e9e5d1137', '6245ca6d0413534b96c73248ebe2d7432c67616385971825683c5f32eb927b83']}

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
