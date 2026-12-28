"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0519'
CASES = {
    'small': ('I002', 'data_instances/small/I002/instance.json', '0896dcfdc7efb285935512a26749c4eafb7d880c3af0450219c5697fd1ce1b8b', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '5c8b29cb81954b51731a6ccf91871f7c0cfcfe62b01a5fd13ee6fc6b82a8aca5', None),
    'large': ('I002', 'data_instances/large/I002/instance.json', '49e16c2369d9c3fdec9d5efbc90bf8210409dbcc23ac4f263494a7d72203b7c3', None),
    'real': ('P0519-MARKVEND-SEASONAL-PIL-v2', 'data_instances/real/P0519-MARKVEND-SEASONAL-PIL-v2/instance.json', '7f5206dc55717f6f19c80ff38add7c14047945577136895da0fa71f85d81c681', None),
}
REGISTERED = ('49e16c2369d9c3fdec9d5efbc90bf8210409dbcc23ac4f263494a7d72203b7c3', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))
