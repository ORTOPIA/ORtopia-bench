"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['0f6b7119f60d513c8240ec4d65a0243719d91fedc7facbc9f073dcffcbe6ba53', 'd55b5e062f1edfab24fa58e306c7d8ccdf5ec655647547fc82a0a8c25e9edde7', '9b422addedb7c6f9e753c080cd43399e005edf058a4b33d21575fa89231f7409'], 'medium': ['78ca1d3cc30efab7e1e24cb0dd8a9ae5566dde43196b20f5cbdb366bdd932289', '00c465f0ebc9f877ca13fe6543d5869e346e8992f1828b94b202e9ad06ca2336', '09ac6befce3aa6d38e648db8fdbc0be0c5eeccbac8980017c0548dd9ecc47e81']}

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
