"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['23aca857add43b6e7417cd4cee1cee76ea55597c51ef1d53bef91b6b08d78303', '55b94a31b523f9f3d8a99b8da3362546542f596fa36a2a34f2276a63ea35c89e', '20c151eba40b7d2abefae0fad161a6956c2a625536452693ec5017d7e79db72b'], 'medium': ['1a21e5e3a641525843f49822a7049907b108d022ddb7b9d4c5b43372a3595cf7', '898c868d89fdb73bd82a1621da9017013aa694e00f5183dceed88915bfa9fe28', '3bc66a02b6080acf941495366a4588b7ed4e741fa792bb1ce49181631fe8c5bb']}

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
