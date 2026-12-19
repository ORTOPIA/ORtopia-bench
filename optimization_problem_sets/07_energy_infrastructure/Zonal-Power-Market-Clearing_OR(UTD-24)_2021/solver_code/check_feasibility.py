"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0209'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '06d738706095afaca51ce26dccfca31ec510e148c88c6c8407c721ab9f4ed954', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'c079c4c99ee3ed659dd6b684289d720ac618137770cd0a8a0b0d79e7dc598211', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '62f1775b53113efc81ad6e843787d34fdf44686c45d8c7c115af6f6d1829ed6e', '53f718e625241496f9da6dea1b6929a374c24887b964d31dcb4d8b985d112a83'),
    'real': ('P0209-REAL45-R3', 'data_instances/real/P0209-REAL45-R3/instance.json', '548a194075718ca8e49d0cfff9528e844f3f513248962eb9d411c5b3cb13e0cb', None),
}
REGISTERED = ('62f1775b53113efc81ad6e843787d34fdf44686c45d8c7c115af6f6d1829ed6e', '53f718e625241496f9da6dea1b6929a374c24887b964d31dcb4d8b985d112a83')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

