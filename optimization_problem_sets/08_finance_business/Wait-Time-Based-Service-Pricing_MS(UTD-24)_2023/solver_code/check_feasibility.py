"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0509'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '212f062118c3e9dceb3a520b6fb2ed26e369b5852beaad9b7b9509eb2f5e6947', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '0431a8bfc600ec0ba90509f995341bb1b1cc13ede326d75ea71546f90c3f6ed6', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'ec8d126527948dc50c6813f082345d087af07d359a374128453cb2e4377726ed', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '8741839a23088ba61aa359ed984d2b79231d8c03528dba2ad562f0ef1f90c89a', None),
}
REGISTERED = ('ec8d126527948dc50c6813f082345d087af07d359a374128453cb2e4377726ed', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))
