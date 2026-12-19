"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['0990695c061dbdb65ea6cb9f52446328c3f67fa6bc9bbcd8b00c55f5d3e40e49', '369ecbd078bb6c5c1ac38f024e881aa0b3fbe6af085cebd58836bb51d0b161d1', '5943191ec89fe7b022c8d03d53020a464ead06eead132b6300164b84ba44eeae'], 'medium': ['4b4ddc46b526e5e6a907c89a118e97c513fa1c9b741b9d4e5ba74c2397732358', 'c5bff0fbe954207f8741bfa175e3271221cc04ff2a974ba15fdd10ff5d15290f', '1b68d0fc0feb87cc8da9865d35c607d4f18463bc2b4ef2fb9b12707b9013c388']}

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
