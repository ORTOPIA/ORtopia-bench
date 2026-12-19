"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['0588c1bdd9c3f5c8127c55b20eb2df1335e6320346877fad88fba8143852ea89', '0f156ef83f60f8ab26cd4ccf419d0f2159791570bfc0dcbf6e0962373b991c90', '2a64f488d2e83e0b546ef85fc6b7f7c7090699984133b507c7ace82342119c0e'], 'medium': ['d61879664bedbeed58dbc2c9b90062e742d5864c5e6297a1251de33966db658a', 'b69dca38f59f42b21a21555c307cdd6be43c5250971be75644c7a83c57922df2', '75223dc0ce1ebf8e3daec48f17575462f0946d22c71455e4e9fd9de8a1fdba24']}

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
