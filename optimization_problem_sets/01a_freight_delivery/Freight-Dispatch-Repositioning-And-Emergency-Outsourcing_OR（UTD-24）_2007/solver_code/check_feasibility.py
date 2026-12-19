"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0449'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '6be47ec1dc8798420933e6270598cbf71164874afd0a3b8bd2580bca4035c008', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'fc9d3eaa281063451f386bca73754dfc107255c9408195c0aa7eff05096b0bd9', None),
    'large': ('H002', 'data_instances/large/H002/instance.json', '0ca570e25f2472136b9865533dce36ec0596f8a7ff747dab374562a84b82c745', 'fd92c060a7157a386fd442119625f1078608303f43630213cfc3afd3dbf0f1a9'),
    'real': ('stb_hopper_20261208', 'data_instances/real/stb_hopper_20261208/instance.json', '69b082d8f1c5a59094892e1ab59796f977213178fdc004acd1025358a0c345ce', None),
}
REGISTERED = ('0ca570e25f2472136b9865533dce36ec0596f8a7ff747dab374562a84b82c745', 'fd92c060a7157a386fd442119625f1078608303f43630213cfc3afd3dbf0f1a9')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

