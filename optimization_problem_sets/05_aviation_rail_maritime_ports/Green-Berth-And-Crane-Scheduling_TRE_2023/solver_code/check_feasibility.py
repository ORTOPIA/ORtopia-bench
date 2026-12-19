"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0204'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '23aca857add43b6e7417cd4cee1cee76ea55597c51ef1d53bef91b6b08d78303', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '1a21e5e3a641525843f49822a7049907b108d022ddb7b9d4c5b43372a3595cf7', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '5fd058a7c20289fd3223d0e0e7c5ab717086aeff9993c3febe2cf1cafa2e4745', '57185dd92ddda07087d9fee34688bf7f96d7de3efb8c4e2d51bc7298326fddc5'),
    'real': ('P0204-BTP-2024-MRV-RETROFIT', 'data_instances/real/P0204-BTP-2024-MRV-RETROFIT/instance.json', 'ddd4f7c10399077e029d78e6706a56c748a5fd42290c13616518a8a2f38fb82a', None),
}
REGISTERED = ('5fd058a7c20289fd3223d0e0e7c5ab717086aeff9993c3febe2cf1cafa2e4745', '57185dd92ddda07087d9fee34688bf7f96d7de3efb8c4e2d51bc7298326fddc5')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

