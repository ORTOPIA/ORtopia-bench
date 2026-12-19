"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['12b6c4964cb4fab97b36fedc9d0d4ae2b44fe81668e2a430d4f5c48de9e3b487', '7877aa1eec469ba320d5ebc60edfc36f20d8a411367406172a3f1fb0a64d863e', '08bbc2e1742f9fcd2bf73e012310d32e55479111c270472569caecfe17746746'], 'medium': ['dd977e6e3a30a26888e1d66e936192c56737b344748b9fc2137c0f0ea7021bfa', 'c9b1bd48620709069adcd9a9f340dc757175d660b33e56ef87711dbe751ebc94', 'ecc9e3ec0a1c9edda276eaa5d8bbd229821a8d47f930890e1319e926840a615b']}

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
