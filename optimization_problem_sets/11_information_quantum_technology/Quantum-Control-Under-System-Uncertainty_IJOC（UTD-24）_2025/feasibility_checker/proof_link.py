"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['61e9cf2b37fa6e1edfe7080192bc68573354424e5e320b6b79bdc7a53e18a8d2', '432d80bd4e878664399460efd6b8f7a8cfd1acb26696a8edbfbfe29c8d958268', '3db4ca3710282e053619630088cf31123f04c325b3ff66507b5f801aa6062893'], 'medium': ['278c9bd0c66fd2caa194b16325758708e6ea99504b5a15aa440f9eb6134a6729', 'bbb0a5a69bd290a3600069543cb29f72ab6e8b0e00c8ce98bcc826bae5780b45', '1fe4c28d414c224a44df175b572af8f2bdc37b8b7c0788c37f111b871f91bb93']}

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
