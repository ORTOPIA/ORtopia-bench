"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0164'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '2ac0b8f77b7d016b44af9fa5925cf9a62aef4af4960c647499e3c180badc6516', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e67ca92ab5e4d04e5e40a4da968c9a6609ac7f288ebba8f39fada3b4009d0bde', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '0710740634ecd110245fb73aa2a835280229d7e4a68c2e97ad2957a32ea0dcf1', '59e9929bdfed1da9806d513a1a300308153016123f25c881169fac8147a6078e'),
    'real': ('P0164-Malawi-results-relay-network', 'data_instances/real/P0164-Malawi-results-relay-network/instance.json', 'a305b028a75eda96704657c8917fb77fadd939bb8e4e8fade24eaffa5534ffb2', None),
}
REGISTERED = ('0710740634ecd110245fb73aa2a835280229d7e4a68c2e97ad2957a32ea0dcf1', '59e9929bdfed1da9806d513a1a300308153016123f25c881169fac8147a6078e')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

