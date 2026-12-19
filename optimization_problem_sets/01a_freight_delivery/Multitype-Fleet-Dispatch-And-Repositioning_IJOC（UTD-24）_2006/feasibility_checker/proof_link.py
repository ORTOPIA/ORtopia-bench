"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['971b183b6480e6f51fd4fa03d8612c52686e40becd9560534a50a8610a3f4b3d', 'a4b0cc4b167a8266fd84c6bd0ec269c43d6ec44c16b190f4546fdb6de69086c6', 'ab6d204c37f0237119de2b414ea47fba358745a1c096460b5514eec85d848030'], 'medium': ['d7a7f851c2b50d9401bcf7fcc3c244384f8bcc45bc42ed357884fb26d022a830', '1d02072c72eb48298225ab9685a4ab76fde713fe7ba02a45a9cd70a5fec2e5d7', 'b71acd2996abf3a2daf8f79b142701bbada44db9c4f9e258b69b819653c3c56c']}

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
