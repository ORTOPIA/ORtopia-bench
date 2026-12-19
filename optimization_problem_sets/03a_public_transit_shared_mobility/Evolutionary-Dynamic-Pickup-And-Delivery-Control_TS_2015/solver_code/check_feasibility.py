"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0484'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '54e70da4cd9ac76f156dcfb852aa78c2a7ecf37330701ed081bf61f442b5b9f4', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '3b5da1595ce2b4a20e4934660c50e7c8f2740510e9d165ffd31aec529b894e7b', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '9e6848759e66d33f1da340601bc51ad3b74c98bd94653bf3f62db005d334ea6c', '58d104ba4a322a90802cd8248e61561078cf94aca8202cc8624a399dcd30733f'),
    'real': ('nyc_shared_202002_20261208', 'data_instances/real/nyc_shared_202002_20261208/instance.json', '2529c44d6d09009c19ad6f95dac041fa8caa1d5cca6d63814ee3270bb7bbb44d', None),
}
REGISTERED = ('9e6848759e66d33f1da340601bc51ad3b74c98bd94653bf3f62db005d334ea6c', '58d104ba4a322a90802cd8248e61561078cf94aca8202cc8624a399dcd30733f')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

