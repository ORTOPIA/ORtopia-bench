"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['1612665af07de288085adb30fe04f97704b00ae99af844a8748ddb6b954810d6', 'a1a3964068ce65f26e9d63ca87a8e73acf0c93cf75b1ee3db415465b97e138fc', '4a5bd0958cf6eac7e73c196aa085a1948c881d3c8be5901156fd92c53b9e8a51'], 'medium': ['704ba059002e626f0395c71fe8bf41bb0fcb33b52143a391f2bd2e1e313812e4', '837ba532b66c4618b4b34d2c1eda0e0630b83d7c41a811622417dafd696b2b18', '124327bfee5fd3a0625bc87f0edc6dd4814957ea91dfea4be2e4ac42c23eb724']}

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
