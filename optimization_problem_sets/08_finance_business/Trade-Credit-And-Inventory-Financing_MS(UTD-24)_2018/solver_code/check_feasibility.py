"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0440'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '88833d43c253c342fa45f511f7190cb1b4ef9d3e0036b02da56110f91d8f5764', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'daf04675e6623891f99776f52a8f7fc37420846c99302971ccf83c36cf9d53c8', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '0e1db89b6910b1b1e07ebc4be5c23173be3e22188c8491f22898cc3d44156946', 'e6189e699cc21163754065898e27173ec78da8791663a2880edb0cda7faab08d'),
    'real': ('P0440-real-contract-network-v2', 'data_instances/real/P0440-real-contract-network-v2/instance.json', '0842eefe60e753d9d472d8bda6c4c442e0d56d4df182f717a2ef935a4afbfd14', None),
}
REGISTERED = ('0e1db89b6910b1b1e07ebc4be5c23173be3e22188c8491f22898cc3d44156946', 'e6189e699cc21163754065898e27173ec78da8791663a2880edb0cda7faab08d')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

