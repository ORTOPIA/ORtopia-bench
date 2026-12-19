"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['df0b36974535ab87dbf42d2b93341174c9db1d48e6b3fc897ca56df1dcd6be85', 'e399ecb9a6bdbdff757cb9069ac125fd5cc6afac6cd1a8440af9bd9e5a6c02be', 'aae37192b1ee5a308a66660e5cb28eafe4bebdd2e065744ff406fb288b533859'], 'medium': ['2998b20a53edb841c99bda39b48695238f349958fc828ee62322dab7a0cdc866', '4d36a5352c52160a797f59bd6a289966f1f9f28d43a574bfaa0754a8f7c4ef34', '8e5624ac353f574f9f56548eb9c45b92478d4bb601c05fe2c092e4dd9f9e6970']}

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
