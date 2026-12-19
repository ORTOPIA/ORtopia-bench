"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0331'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'afe57006ddcadd2cc67d22151e96a2f506405ee31cd092fa3be1d14d67891dcf', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '576508d2c33749b9113ae9ea3207b928c5a08556513b1f5e6065f5704d2349e0', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '7877c30f6102e5a27f1487eaf9aaf77b74458a707037af671f234231846bfcdd', 'fc5c686e31d378e1973f458097b565b3f227415b98d8b1f0b96e69042b1afaac'),
    'real': ('P0331-SP-locker-couriers', 'data_instances/real/P0331-SP-locker-couriers/instance.json', 'f98898f0b1434e1d5d2257c3fa53c7773fd1c0ac2e1303b0882c3ae26c5bc277', None),
}
REGISTERED = ('7877c30f6102e5a27f1487eaf9aaf77b74458a707037af671f234231846bfcdd', 'fc5c686e31d378e1973f458097b565b3f227415b98d8b1f0b96e69042b1afaac')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

