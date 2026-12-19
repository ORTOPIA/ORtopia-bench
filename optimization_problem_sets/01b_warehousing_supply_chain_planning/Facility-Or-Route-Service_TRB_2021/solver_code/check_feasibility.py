"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0414'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'efc3290ccc68c1134168be4efc799b19c418b0d3fc2d10f73b6a658e64b092ec', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '513fee75ef9a32b4277c4b060393253aa954802b3989f1c5da79d446eb0c49a8', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '83c81b3cc613c842fcab3464c8d3f143bb59fb558c656caf49b2a13d74fe8fab', 'f6bf37c72248318034d649d7e1a97fb6b722697e297544fc8a53c837d6e38d61'),
    'real': ('I002', 'data_instances/real/I002/instance.json', '41d591f5442a36b9c3cb371c105d4ebb3c4a8192ad090ae0e4db96139156bcc8', None),
}
REGISTERED = ('83c81b3cc613c842fcab3464c8d3f143bb59fb558c656caf49b2a13d74fe8fab', 'f6bf37c72248318034d649d7e1a97fb6b722697e297544fc8a53c837d6e38d61')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

