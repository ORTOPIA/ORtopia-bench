"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['9fd246d65900465f4199289b58218922b5716d8bd34d828feb6fd46b2a38e596', '1df6fb8452fa24f8585cfaea481650f60508bf8a277aa783edd8a874a31773db', '869dcda8493c1fdf12a3da208aa59f73a0e22c5843bc913e12db983e4027abc2'], 'medium': ['182d3060265f80bd8b081a620f41bf33af516a7b303af325ea10af43cace5a9c', 'b88abed4842ec0e40b551aa9c6ba9b3cf85ef16852a3f31ae5710879da15454a', '041f644f26bed4aabdf3982a089f59a87ef4f556a7b114dc3bfc1dee6ad61ee6']}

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
