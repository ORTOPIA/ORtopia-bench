"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['cb35aa7cc33a68b2a3dfdf37fc6018716aa7cebfc8635a888a9173f1fa970de2', 'c432b15401e09f689b02280c4fe7ef038a89a4228c3000a54ba35b827b4a1b98', '88c3bb04e1a1def78c576fa99eda5293e65fa64aaa4713931ad3ac0da115db7c'], 'medium': ['e923afeb1fb797fbca91da3c4ca6b154e692b13bdc890e7af1cf36fa370ddf6a', 'e29d2e4d542b99b4bd578047242d54e5346e5d059922353a5a750fba16434af4', 'a52679ea68a48f04be009c810d078e7b2bb231bc09f0f379fb5e56a715911e79']}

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
