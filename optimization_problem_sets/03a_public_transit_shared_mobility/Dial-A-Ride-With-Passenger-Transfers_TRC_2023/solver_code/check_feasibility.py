"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0047'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '85b7e598bec3717db1e31f4314efef0f11d03a88f1d0f460279b3d14d4723a47', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '1a5893e04378bf5b888e73b3b33dd5545b84214a4626424fcc880bf83ea869a9', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '3d7085a786b3ded2e2fd13b8c1233a4e72d06b1555fead7678810f136695e088', None),
    'real': ('P0047-REAL45-R3', 'data_instances/real/P0047-REAL45-R3/instance.json', '11a097c204c83e85de66343d1c485b224b3dd7afdeaf03f360a7ceb3de9edc8c', None),
}
REGISTERED = ('3d7085a786b3ded2e2fd13b8c1233a4e72d06b1555fead7678810f136695e088', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

