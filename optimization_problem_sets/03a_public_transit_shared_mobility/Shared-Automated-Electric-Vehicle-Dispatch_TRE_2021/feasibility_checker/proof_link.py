"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['dca526425dfca39dafe5e49896beb601befa8d7415bc2ab96113833fe9ac799c', '81436b39aeb8bf7ff6013c7043071ca17de69252787666a6dca05c7a1bf70952', 'd946127fac14cd36ffb1ff80c9a071fb5344fcb156dc176b0dcc7364bf83562c'], 'medium': ['e43d836ce037d788a8ac6b1265e573653e0251e4488afde3213f20582da38050', '61942d4689fd80b66371400d03ba4be48a04a3445c5a8b8a3ce1eef2ab8ffe87', '60ed658aa23873f922c24ab2b88e2854bf0b9ab71ad00046cd25164fc5f392f5']}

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
