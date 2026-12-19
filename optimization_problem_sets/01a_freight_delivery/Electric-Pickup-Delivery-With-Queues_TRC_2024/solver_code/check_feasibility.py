"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0011'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '5019847a9f70ae65d351d329cfb9650440cd698e481b6d8115dca59bdc7f2382', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '58c09dc84a7a6658bebdd4a8576a1358bb9032868062fc184c285fb7e89199c6', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '5b0ce4a0138541f9536d4d4cd74341aadbf650e06b8209b331277215f7e6202c', '6f739c983137ddfee3fa81c0dfaf0f91530a609c1513d02cfcc50f4fef3e2da8'),
    'real': ('P0011-SP-cargo-cycle-single-plug', 'data_instances/real/P0011-SP-cargo-cycle-single-plug/instance.json', '3d7f666aae30879f9629e252c395f742e2d39963a71f17a7f69f0308b17f1667', None),
}
REGISTERED = ('5b0ce4a0138541f9536d4d4cd74341aadbf650e06b8209b331277215f7e6202c', '6f739c983137ddfee3fa81c0dfaf0f91530a609c1513d02cfcc50f4fef3e2da8')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

