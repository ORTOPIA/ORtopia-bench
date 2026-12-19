"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0278'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '9c1154d8c64a707d5e78389c52842377d55aff59c7d83c8925ad3b932dba802c', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '5c2eae2203a53bb69f121a8b1f785c207bffff6f91df58e1c0a39aa8650ce45d', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '681c19e60d47809db0b2a57a2c107f30b33c5c5766c653cbe9e6746bd2029d6e', None),
    'real': ('P0278-ICAPS3000-1-FULL-FIRST-DISPATCH', 'data_instances/real/P0278-ICAPS3000-1-FULL-FIRST-DISPATCH/instance.json', '976b33fd25f86f186ee0fd2c7bb5027ed25a6dd1fe8ca17c3fb7f83ef40216c8', None),
}
REGISTERED = ('681c19e60d47809db0b2a57a2c107f30b33c5c5766c653cbe9e6746bd2029d6e', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

