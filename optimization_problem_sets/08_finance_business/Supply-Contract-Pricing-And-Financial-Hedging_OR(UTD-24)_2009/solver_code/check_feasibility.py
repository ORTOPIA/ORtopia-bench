"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0455'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '6e06e2830e7c00edd4550fa3307fb4afccce60aa71867a5752a6611806167a85', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '0fe5c90ab3f9fbcbd97f563b9ff7e91dc45c9008b60d2fc74bd34e929f9ac097', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '31d17e596b17f2f37dda547a155588fffc1e60c751cffecac919afe3a0a779b1', '62cea5027195d114483b0762f922f2c418cb3145156176ae21ce8c822e97e54e'),
    'real': ('P0455-OMIE-bid-depth-and-hedging', 'data_instances/real/P0455-OMIE-bid-depth-and-hedging/instance.json', '94805adda44e71c26543b1350d5c35564d9f3240a995939e373b2cfd8cb4f11b', None),
}
REGISTERED = ('31d17e596b17f2f37dda547a155588fffc1e60c751cffecac919afe3a0a779b1', '62cea5027195d114483b0762f922f2c418cb3145156176ae21ce8c822e97e54e')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

