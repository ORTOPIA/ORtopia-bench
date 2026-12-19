"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['c4b49f1a825b50bd8269e6ecd017d430bc5552c4498a5ebd4920437b3d88787e', '5f00ec28b0777258a54efd006f170cb65fdcfc8b98c96280e415f9be84ed78e4', '3a93de2a48f08e849be87523e81abd20bb5e3db3c3bed39dc02e85b1c88103bd'], 'medium': ['b0bff8da4a37e1f88e516ad492d0cc646a4d04d063f1f526f11f486f071ac18e', '3385e8c509d47b78848de256308090e75798abf30a8dd2e36ad095882e02ce95', 'b947b1457c2d7b93007dd3fbda3767e4fb092e2f700cc57da5356408bf661fd8']}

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
