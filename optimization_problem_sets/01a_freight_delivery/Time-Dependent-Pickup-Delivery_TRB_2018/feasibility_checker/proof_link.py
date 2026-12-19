"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['70f60483429955d4d3b352353d86fd7f30614c310026baf9011aaa61010fde08', 'b27ed4149dbf7ff19201b71e6e443b8f5403bb3d2ce5fa661a02690971a969fa', 'e4d79c2074c28ffead3e896d504fd4253ade6a9bbadfc4084800cb5617cbd161'], 'medium': ['febaf429439862327080adb653153b38ec736156773144205df8f1164851e8b2', '70d64e21585a64dc56e0f61b68a61d69b5fd4c23ca9706b849fe82706728eed8', '72818c05cb3fe844835079fae1261fac1b0705bf4cdb93486376c2eface9a022']}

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
