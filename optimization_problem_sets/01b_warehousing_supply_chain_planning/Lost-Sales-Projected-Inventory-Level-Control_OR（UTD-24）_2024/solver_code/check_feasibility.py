"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0519'
CASES = {
    'small': ('I002', 'data_instances/small/I002/instance.json', '01a4a8efdcc88b6663ce72f7cb73d245e61634a665e981fbab45f132880945d2', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '5fef4c1aef4144b5b947ffa42dbbef9a2336a5af76c8b9e58871932078be68d8', None),
    'large': ('I002', 'data_instances/large/I002/instance.json', '99002ee6ec07ea785f1470ed196c331f48042c85e393a07056c972edfaacc141', None),
    'real': ('P0519-MARKVEND-SEASONAL-PIL-v2', 'data_instances/real/P0519-MARKVEND-SEASONAL-PIL-v2/instance.json', '7f5206dc55717f6f19c80ff38add7c14047945577136895da0fa71f85d81c681', None),
}
REGISTERED = ('99002ee6ec07ea785f1470ed196c331f48042c85e393a07056c972edfaacc141', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

