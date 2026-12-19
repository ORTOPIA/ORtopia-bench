"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0541'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f6dba592dce34bfde66cdde7870bacb2affbd551f2a203ad03cb283b308f551a', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'dd71114827f413aa9a45fd671f1b6336c1da8d86c2892876f7119bc33b7c639e', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', '0d85420cab81162aa8418f146c1e34dc45488eb7ee4a14d319b32b8862493d25', None),
    'real': ('IV-08', 'data_instances/real/IV-08/instance.json', '16b1389d1749d85217b4e82d1528d1f4cf77a7ed84afe2b5f7e9c73a5c58485a', None),
}
REGISTERED = ('0d85420cab81162aa8418f146c1e34dc45488eb7ee4a14d319b32b8862493d25', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

