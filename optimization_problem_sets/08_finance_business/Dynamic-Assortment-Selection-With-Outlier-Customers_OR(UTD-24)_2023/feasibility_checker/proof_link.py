"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['2c1f589dd1635896775cc6085d6a3ff63d063f066d4129a62c7c0cafc4d0f571', '995a8af1e657de7bd4a69f6a5e5aebcc4e138f43390049cefc9f6cb76bf898a7', '5943191ec89fe7b022c8d03d53020a464ead06eead132b6300164b84ba44eeae'], 'medium': ['1068e9e135cace143ebadbaa9346939890703ed37163577d3be9ba8d5ebaad0c', '51b494ea74757d056ccbfc46e276d7032ec662aaf883850f9fc0cef9ef4c4370', '1b68d0fc0feb87cc8da9865d35c607d4f18463bc2b4ef2fb9b12707b9013c388']}

def reconcile(pid, tier, fingerprint, packet, path):
    required = BINDINGS.get(tier)
    if required is None or fingerprint != required[0]:
        raise ValueError("No published certificate binding for this input")
    payload = {key: value for key, value in packet.items() if key != "benchmark"}
    encoded = json.dumps(payload, sort_keys=True, allow_nan=False, separators=(",",":")).encode()
    if hashlib.sha256(encoded).hexdigest() != required[1]:
        raise ValueError("This decision differs from the abbreviated certificate. Submit the complete new candidate instead.")
    if hashlib.sha256(path.read_bytes()).hexdigest() != required[2]:
        raise ValueError("Unexpected certificate file")
    return path
