"""Bind a compact published decision to its original complete certificate.
A matching pair still has to pass the mathematical evaluator.
"""
import json
import hashlib

BINDINGS = {'small': ['f110afcb1a8c80a33aa24d023be232330fc0397efaf0b6742adc58002a59ceeb', '50bf79bbf78db58b9c54c90885425028b737f3a46c146b7c1a5e049d110f32f3', '03b7dd1d2a4537571c9643cacb0feb6c518e662e819e73499970fd4f8286a856'], 'medium': ['a4d2cfefe0ce54eca44b20983fabea0e81dcfff0c2df53b36f97f1a721cd52b2', '023a691d852f7895196302131d613b735a91df0a9a77bc855be9b669553814c9', '08e1cbca4468870d6ab8ee7437a73fb9a4e78ea5542d19c8edbd288d2d675526']}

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
