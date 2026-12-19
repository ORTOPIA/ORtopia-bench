"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0035'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '3903752db21c113ad8ac112a5043dc5be8e1f79c8ad90cee73c4b2670f3c8eae', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '04e2720ea990635fafbe25dcb09689b89fa5c16a4598bcfb82fbcc3bb8ddfaeb', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '0d611bfe5691bcd2f0099c25e1d63bd8a82805d19332d62fe1aa4bccd0239fdd', '36a064250e85fff1821e8b9296b2e40f94b0bb60c34b04170a954b22c0e1c55a'),
    'real': ('P0035-REAL45-R3', 'data_instances/real/P0035-REAL45-R3/instance.json', '43b8c2c6f260c665fbed879e80eedad49667624857ea8770beb1546b6f8fea32', None),
}
REGISTERED = ('0d611bfe5691bcd2f0099c25e1d63bd8a82805d19332d62fe1aa4bccd0239fdd', '36a064250e85fff1821e8b9296b2e40f94b0bb60c34b04170a954b22c0e1c55a')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

