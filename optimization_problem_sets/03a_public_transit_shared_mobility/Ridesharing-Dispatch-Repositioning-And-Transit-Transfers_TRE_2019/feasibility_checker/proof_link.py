"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['db65ff397a71c199c706aa1cb50e724fd5602275e74dfcd8069fbea249d96bc8', '5c32f3d776f030c3f5cc7bee7e7e65b4566e037d9f5974ba37bc2b538c940b61', '60737628be086748a84f1e52a83d95f6b24b1980b4a772f5fc274d0e6de07a0c'], 'medium': ['2873416dc3affdc07fa2deef9004ccf02257f77a15bdeda8429d54a3d5a4ea75', '1e065679d305a271aaee068fd879cfeeb18d12449ee380d35a80be7e17a7ff25', '645d878be68d67c68c05ece6a86047bdf1d1d5c2751542a4de62cd0636002a99']}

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
