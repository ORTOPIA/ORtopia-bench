"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['d29e44433631a1bb857e3cc10b5ed6f7868f28c3270b6e8beea13292ac823a74', '004753d846dfecd5cc5223f868d1a8afca33f1efd46d481f7535c849261d7e50', '2d9ec6beff0836763c936a0e9ca5c8b16d58aabbdc4452fe65737093d0aa4599'], 'medium': ['8be67c14068785f9046bc30bdc72b667aba4111b61fbced738c1fe06c720ee20', 'b5885cbe5dcd744054e0cf4604ffc22226407ed2a1a7fadae3555842fbfe453a', '69b55de0ee17999c1a9e0b4ba9dcb42c53aa57cb6fb2da715f47e7ab8893d460']}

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
