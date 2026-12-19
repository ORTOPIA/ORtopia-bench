"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0479'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '781ce6d784eb61e43f90b57a251df577f1f4b9e61009ba9d725560c44b974496', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'a9d5dc861a6eefafaa3d4ad866e4d6864ab8988c6fbd36c5480b3047be09ef71', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'cb65aa6f2cdf3deb22b4bc4d812e0ac3e53aa163f967f35912603cfcb88e45de', 'ce50baf11d43e12351f6898cc8a910433f0e4702f60bafe6d585643dd1393fbd'),
    'real': ('P0479-Vicolungo-Full-GP', 'data_instances/real/P0479-Vicolungo-Full-GP/instance.json', 'c2d1356819fc0cbda5d600824af3522028f0cb6305b63b9c60ea4d967dfe3db4', None),
}
REGISTERED = ('cb65aa6f2cdf3deb22b4bc4d812e0ac3e53aa163f967f35912603cfcb88e45de', 'ce50baf11d43e12351f6898cc8a910433f0e4702f60bafe6d585643dd1393fbd')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

