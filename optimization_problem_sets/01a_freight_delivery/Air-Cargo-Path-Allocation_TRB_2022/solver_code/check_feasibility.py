"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0411'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'd29e44433631a1bb857e3cc10b5ed6f7868f28c3270b6e8beea13292ac823a74', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '8be67c14068785f9046bc30bdc72b667aba4111b61fbced738c1fe06c720ee20', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '51eba5669c0d07dc3a53d9b068287735ae78fb3804a9952fc0c69e0a95065998', '6df7f2cbbbca83e3bdaea1aad9aceb9b46a9c467cfa3dd15f81deb295ff9a343'),
    'real': ('P0411-REAL45-R3', 'data_instances/real/P0411-REAL45-R3/instance.json', '2aa2000e8407bce6a3cb731e782b2c659b3e5f01de317cb2ca2b8ab0edc6c63c', None),
}
REGISTERED = ('51eba5669c0d07dc3a53d9b068287735ae78fb3804a9952fc0c69e0a95065998', '6df7f2cbbbca83e3bdaea1aad9aceb9b46a9c467cfa3dd15f81deb295ff9a343')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

