"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['6c73f54468414cadc3e157884b8fae0e7d8098d6a79dbfb6d022b31974dc380d', 'ea6e6059d4aff2ca761bdbdb476d6a9446bea2a8307af8438bfd81dead827e92', '78d6d79597d571b2360bcc59ee3a76717d43ff8b2f08de94a01302ec780be5a8'], 'medium': ['936e776705f0560e11f6d21341f8d7ca21b4ffe36faf3c0ba22536deff408318', '64ab1aa01b78fa582350433a38f994b8b8447f053326403c019dafeee832f41c', 'e4d475247d43035b5001c9a2595e596ed9fc8101d0ee458d910721e0b0473a1a']}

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
