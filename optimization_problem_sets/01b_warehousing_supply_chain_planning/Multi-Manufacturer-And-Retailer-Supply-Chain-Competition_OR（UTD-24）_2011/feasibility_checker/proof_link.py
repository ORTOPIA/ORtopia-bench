"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['10a85344400a608b9c0a9b1294606075029d7b7f57a91abd33b2de79c64ece4f', '68dceedf3efd26ff7a9133d940c5a78569abb078aa5fb578fdfaa5ddf7389a6d', 'a8043799bd7bcec90702b1c2b7554e9d85a5b85fad48f230a6429492ff9eef94'], 'medium': ['2e02399ba142d628b838f4657a96047692bb5fe8dc53a3b0dd672e047d973c9b', '7f51450a93237c0cea90c3edd0c1cc64e1bad3565240455b37de4c74c3faf279', '602d690f005457e1973269e941de43a1a0768105dc16e8a5cc2853d0bd7a5cc9']}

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
