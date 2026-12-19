"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['643b8c881821d00377dd0aaf05821f4a1fcf4440b0de1c0ce5c50ae3ea10b109', 'c92a796237134c777d4a968db63a016681f7de91da1f3e5bf17ce74537b60d48', '84f003f934b44160828ce7190aeeec85a6e3c1ebf10bd7720892ac779765c576'], 'medium': ['750101ea59c8e85b8809eff1b45bd5018f71337d4ee847691b222d05ae429e19', 'c7ef7374fecdcdfcc4acb0b0facbbd2eeb8de2a49a973dcfd2e7db20ddee9521', '1b644b3f82cfdb85218b69e53ef5d1a67ac9474b030813fe6fd4b409b567a1f4']}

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
