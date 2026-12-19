"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['6e06e2830e7c00edd4550fa3307fb4afccce60aa71867a5752a6611806167a85', 'd9c4bad69dadfd246cfa1beaa0202dd79ca5e7f7e0a792532c3cfb930632cb3d', '4d0e4ad590daf624dfcba739d7585dd07c6bc0e9235c9a082acb9297211d8a23'], 'medium': ['0fe5c90ab3f9fbcbd97f563b9ff7e91dc45c9008b60d2fc74bd34e929f9ac097', '11640981fb887908c011a7622fbc2eb54fab84c7fe978855580c3c1681f88627', 'b7276e9ba7cf3456421614fffc485c43533782beb50c687001551f03622b318b']}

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
