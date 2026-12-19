"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0191'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '2d6b3b85f52d7d838ddb4e95fac2d4ff5c4d76230adb166519a086a6ed64a571', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '1b57261fe107ecee7aa4cd4e70c1344011adb652b29dd5a47807ebabec601809', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'a7c595d5f4e25f2534f611f6a95f96cef75a257b5bd1baa52f67abdc605dba81', None),
    'real': ('P0191-OLIST-SP-20180119-TRUCK-MULTIDRONE', 'data_instances/real/P0191-OLIST-SP-20180119-TRUCK-MULTIDRONE/instance.json', '3198d0a8be9a0fbbe6df98173b2ebd2ea10c19083b42b3588f4acc01081a4b58', None),
}
REGISTERED = ('a7c595d5f4e25f2534f611f6a95f96cef75a257b5bd1baa52f67abdc605dba81', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

