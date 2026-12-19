"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['8d111009d07e0ac80ad5c203b3188196825732a4ef4ac56fa0e8f56fdc3b5281', '27af4899f29918fb5760d7c690df9887c3f525f6521d77e1910de322e2f60aa3', '5e98c306e238f01363b4f71217450959947f2cdf77456a5241e10f802cee611a'], 'medium': ['87fb30dbb14ef9219c0a4b3d887218067731f76202dc0833dff05c83b8ad88ee', '9bfe00814c6e5dd4ac21b49ddc8472de86ff523f32d11bbca297b18cbd744d4a', '1fe2db90772562e1872cf2bcfacd5b03ce5dfe466584f95e424e006f983531b3']}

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
