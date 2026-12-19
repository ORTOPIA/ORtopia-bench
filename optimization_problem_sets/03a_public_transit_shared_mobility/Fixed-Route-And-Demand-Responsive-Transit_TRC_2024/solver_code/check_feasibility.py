"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0123'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '92f0ae4ee11ced5dd5d6b0d20b424d8fd34be1ffb76ad751df4d56e1692ac6e5', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e1a3fa44df98170db59623eb708cd69829ba806c876301c33600429b42137139', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'b8a290150edef53d924b3d541d14a88f75d8bc65741aa3e3b359e7b9925df492', None),
    'real': ('P0123-London-c2c-Oyster-2009', 'data_instances/real/P0123-London-c2c-Oyster-2009/instance.json', '0068cde9ab131179028184270c36bb5702ed545cef790a48128b2b003dd21958', None),
}
REGISTERED = ('b8a290150edef53d924b3d541d14a88f75d8bc65741aa3e3b359e7b9925df492', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

