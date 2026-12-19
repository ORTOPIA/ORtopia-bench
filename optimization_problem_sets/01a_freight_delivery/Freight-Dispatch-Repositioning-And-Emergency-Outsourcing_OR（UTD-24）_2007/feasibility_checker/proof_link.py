"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['6be47ec1dc8798420933e6270598cbf71164874afd0a3b8bd2580bca4035c008', 'e7d54685a2b825090ad1a4d39206c99f120889126687d8584ab6781558934c72', 'd5075acaabd23dc590f9e9ab1b8254554bad492fdf0bac605d8c270f98899a72'], 'medium': ['fc9d3eaa281063451f386bca73754dfc107255c9408195c0aa7eff05096b0bd9', '97275116227ae1b28cb42b2d16f6ed177563db879710138a416c3fa335358b76', 'e21bf7ad0dc226f28be9f0b8a236cfb151afae4a8b8118f262e75c793285377c']}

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
