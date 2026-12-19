"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['6af8fc0c74fcc780e1ccd752cfc952fd2b31d948b673ce245c9890951f37e7a4', '19ead1edca23a3e929737154dcab8db71472eb5db6398d146c357ac3a612318d', '832fe55dc347f8cf08c3332a833ecec4138d55204714cf4235b8bc4acb651506'], 'medium': ['74d7be2bd267c05a67e917fcc05654c96cc031bdfa56da15b19725236709c8a2', 'c14840d5b1be52bbacd347bb3c92f3aec54d0fdbf12719a65b166592a9ba9e16', '16480b377453cecec029d19921d55819355ca9f92c19a1896b15c1f559cefd91']}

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
