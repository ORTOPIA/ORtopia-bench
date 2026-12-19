"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0072'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '40b5669ae26ef652c2da9af0c445eab95266257c852ac3f5e307d81124907cad', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '2c35f9686e3ef0e713014e5c2596757b6049617a74891702e9c3e305faa557de', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '6e25d15918ea4d1c206e66864c5f429318fae88e76b3e826d6b1a3b01694cb10', '4c4484981007abc78588a401501fb300fabc6298093466240152c0e9d7314431'),
    'real': ('P0072-Curitiba-two-airframes', 'data_instances/real/P0072-Curitiba-two-airframes/instance.json', 'bebb33cee9f502f08be02201352d3ad31e2b4018645c9b48b8265d6fda6c5d0a', None),
}
REGISTERED = ('6e25d15918ea4d1c206e66864c5f429318fae88e76b3e826d6b1a3b01694cb10', '4c4484981007abc78588a401501fb300fabc6298093466240152c0e9d7314431')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

