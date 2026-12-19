"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['36d94e44902ce63d5450eb6701bc7ddaa882c224ec1b408669307ef2cab34df6', 'f8cf2c9bc8f69ad9b1e748c0240b4f193dd06d47765d6d307f30bcf0180ea9b9', '1c15fcfccbde237639eec1c784ab95ae35629f77410f32d848c1a61869c73c60'], 'medium': ['edb0769235dcd8ed340bbd7b3468ec153f2c9b201e55cc2cb075cdff127f97b5', '1892e5d9f80ce99d76fd10225e376d3739c9216959da6805ef8c15ed7abcc4d3', '61cfc84ba67e5470d3daea467c7737a0f31e167ac9caeaaba01aa9e8a4075751']}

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
