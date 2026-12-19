"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0445'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '9b9b3097bd8c0681aed43552af34ea6debceaf17bc5b5dfd82224ce680f16593', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'a825cd993324fae91dc5258fe42b6d6f250c62afd62bebffd7f75308a7a7b987', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'c1c876710cb1cab8cfe99f04c82ea4bf33189ea637f9f878abf5b3c51609a1a1', 'b6c5ea887b5591e2a53de0c9e2651446d941cd3c88cbe1001248acc3e735b324'),
    'real': ('field_case_20261207', 'data_instances/real/field_case_20261207/instance.json', '0cab9268db7664893f16b4184fc30104cf72e9aede71c6a0c36f1439ebbae558', None),
}
REGISTERED = ('c1c876710cb1cab8cfe99f04c82ea4bf33189ea637f9f878abf5b3c51609a1a1', 'b6c5ea887b5591e2a53de0c9e2651446d941cd3c88cbe1001248acc3e735b324')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

