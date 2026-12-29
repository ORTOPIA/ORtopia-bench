"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0068'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'd53aa9987489ca01c0b1063fe86046123b0b75167bf86349818a0c19fdc70ac1', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '36fdb0aefc5ad7da3d673a91e0661b756a4034ccb218a9ca0495fc3fddcbdcdd', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '02dad249d7f09d20b3a1d067497e576e9c95876746f39ace2f01a881dfcc28bf', 'c8a57eb863acd3d6da350e0976fa538e28df6ec35854374c2e5e107509c7b8b9'),
    'real': ('P0068-REAL45-R3', 'data_instances/real/P0068-REAL45-R3/instance.json', '1b7e4d2abca7172bea4509ad1b56afc8fd9ace5dd9dc9e2e4ab73b88146a8b95', None),
}
REGISTERED = ('02dad249d7f09d20b3a1d067497e576e9c95876746f39ace2f01a881dfcc28bf', 'c8a57eb863acd3d6da350e0976fa538e28df6ec35854374c2e5e107509c7b8b9')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

