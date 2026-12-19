"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['f6fb0b0f821eeedbf1fb0e7997c943a32929c414bf51d0003a76f576ed71ab5d', '788689a4084ae74fa16b64fc43b329bb3aa7c09d0f5113598fb99b66462dc458', 'c9e52b1fa13a8f9a603d711a17f210b52e4954d8d62afc78ddfe8cc3b47fbecb'], 'medium': ['d7f652947a7f3a9c37eba7b4713b01fdf44be92b9262c62b697873c7497f2b84', '7919ac20c1ae706cbdb68e9876adee104470c6945636c717949cabcae9a230d8', '8427de610eac147877ff295cb6e092fe9fe200af0df084c98a20b9d4b319d1d9']}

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
