"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['00b68fff905bf7db20fb80bc17436f605527d7592fce3b2a54f04c64338e8f45', '00e27dd661611b8a7ee2205514c57e058d2ed2521c1e3f2d9f4be258df2b1b35', '0aeaf9a0b2c8aabd9829812a7eeb7b74f91dce43997add20cdc6de88bf3e13a8'], 'medium': ['b86069db6378a1ed23553bf69ceaf0f08cff18f6e4d58158d9b10a363558fcb4', '25681eb50893825a4f9950c618f857b72d988fe23077439af2ffb835ae81f670', 'b74c4c59b228ecc0ed55c9fedace4d31d8566b1182baa7ed2902b793facfa8cc']}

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
