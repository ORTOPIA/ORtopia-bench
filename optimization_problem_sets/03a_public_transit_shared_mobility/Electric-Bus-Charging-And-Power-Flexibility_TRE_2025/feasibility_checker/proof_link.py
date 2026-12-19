"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['90196f1e563c8e3251de1a427b8f68e38ee5393b9af4e2eecbc81ccb040884aa', '0292841bf39f07b0365f0eb9e4dc3b420d3844a1f3024ef811a2f1296117b244', '2c980b9cb0ddf6676d2cc4c1c7f75bd461b515725e75057b19edc6190d11bd7f'], 'medium': ['35f2ca03205c53402cf3e6666cd5a0d3ccfa42bbc8dc7ca221992ca9e5faa988', '76e290b99b70f25dfab1cc882aff7361a1fb9315f47958b5a6eb3968e5a8087b', '07b097cf28b44ca57a14ee378f78e6e374800ff5d818e0074d7f7285e7e98061']}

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
