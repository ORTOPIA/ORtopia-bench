"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0026'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '9f64f7ee858b3fd6e74f8619dd5a9ee6fe225cc4bb181d5e47279ccfeaaa726c', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'b832bc38ec450bf47a69746b74d59c96099dfda25b464e3724241fa50835bd94', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'e75460902a5f4657402d6bf390148a9a37b4e2471f5021fef0dc862f49703ff3', 'ad7817efc7ae7db0c4654116781d34a5e7a872c2f5425d6584c7a41ecaef180c'),
    'real': ('I011', 'data_instances/real/I011/instance.json', '35b06f1f6a6b5dd14d9e5543cd7fe978f9a8e8e2e19e83eb5de528a3b799d94b', None),
}
REGISTERED = ('e75460902a5f4657402d6bf390148a9a37b4e2471f5021fef0dc862f49703ff3', 'ad7817efc7ae7db0c4654116781d34a5e7a872c2f5425d6584c7a41ecaef180c')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

