"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['5000f49f4f48d2fa416e7e71926d646e9eb037381da347cd7da1646606f4473d', 'ad803b015ef16239d6e8752a38467c67782b7636fb6125bd65791f043642e090', '11be4881a3349f8b605468e0f7576a130ca3b5b4488aefe1ca53150402e7d007'], 'medium': ['d68076d7d12679c8232b9018bf9c6e010dcd49f762623178bc5fcfb39d73d8e8', 'f9aa23470d8794ebff6a61db07466c2247d31e31dc7f682f14ceaff73cd65035', 'b069eeea95de9847e12fba2e5185a4f05bba86c0d9a7256b2ef33340406c8828']}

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
