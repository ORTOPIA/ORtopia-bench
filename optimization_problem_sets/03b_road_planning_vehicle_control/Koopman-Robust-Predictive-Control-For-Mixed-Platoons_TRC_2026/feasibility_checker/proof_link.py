"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['634377dc8320d36e50bba66e2545c013496f4bf0e2845a971e9af11a0114757f', '6f9a12b0fa0c2f7471ec08758fd96c45dc5fbf72e91a25ac649948186ff2f22b', 'f0b454c68a342a4eb56481ecb3e4c44a82eab4d981a88c3684339a75f72514d0'], 'medium': ['3bdc43628934130d48ac1bedbc774cc96cd06be01152bb9a4aea2ad3556d1ddb', '8e337c52cfc1c1ec9dd0502955f55b1ce1f7cf88603d7c514398ceed6352e22c', 'aa95a75e2f38bd430d7cbf478272c354da6320e05c15bed45f54b6c342a27a3d']}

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
