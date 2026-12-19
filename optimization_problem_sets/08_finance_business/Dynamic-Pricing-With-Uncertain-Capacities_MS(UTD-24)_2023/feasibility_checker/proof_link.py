"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['2d67b54be1c639fb6284cc3790f757cfea1af092e80d4cb6eef3cbe69e3dcac4', 'fd37313422b48f85421d31abc08afed659700f5f3f06d8aff13427d56825cdde', 'f9c3d04a0c7b2b61438659e6987e1ba947b711267d259da66ffbd542fce3edd3'], 'medium': ['088679f0738cc9185f7c4de02b4aa332ef0344d2e6d98b7288b618f16ff4df79', '5a056f352907bb27abe59a70e10cc52045e34f2eeb92c73515ede99d05a54267', 'e0bf89c9495087715b5b6bb7a5ec2dd4afa69fd60f9fe4b528854b1348101f41']}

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
