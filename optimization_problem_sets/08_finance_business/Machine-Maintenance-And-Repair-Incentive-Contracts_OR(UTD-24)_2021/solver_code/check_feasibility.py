"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0511'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'd6c990626a371eaebb6ac008cf071b27eba1e024824214bf032fc3fd237bc1ce', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '139d092627a9700f22d108cdf0a7c9c518ab07f079c25eb69c33b6c97b2fa14d', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'e82a3c5c5abecd2cfe546e0b6c8a0a4b7b5c498f787b080ad49bcf501cab7150', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '14ec9c804930278a57100b71ee26b954ea33746720a99931d4100d07a832868c', None),
}
REGISTERED = ('e82a3c5c5abecd2cfe546e0b6c8a0a4b7b5c498f787b080ad49bcf501cab7150', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

