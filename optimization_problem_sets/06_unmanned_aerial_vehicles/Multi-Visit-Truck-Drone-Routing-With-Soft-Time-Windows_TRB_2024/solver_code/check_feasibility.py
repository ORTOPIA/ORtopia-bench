"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0470'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '9a84dcefa59994c0c7d4974e4f039b144ff26c9a32f2278710a979060fb4f58d', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '6efe804c7386a12573a19e2e279e13ba006c95d7e18458d8aec2d19258b43297', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'ddcf8d2eb03ba5ad770b164994e42bb050696029067f4db8491be6ade7f92c27', 'ec2f954fddf35c745d9cb564ba83471f53d9116864b8e4f35075a035cc862b1b'),
    'real': ('P0470-SP-Clock-Optimal', 'data_instances/real/P0470-SP-Clock-Optimal/instance.json', '2c723742822567419e1e84c1a1daf642256997818d146380419cb833c53ee5f4', None),
}
REGISTERED = ('ddcf8d2eb03ba5ad770b164994e42bb050696029067f4db8491be6ade7f92c27', 'ec2f954fddf35c745d9cb564ba83471f53d9116864b8e4f35075a035cc862b1b')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

