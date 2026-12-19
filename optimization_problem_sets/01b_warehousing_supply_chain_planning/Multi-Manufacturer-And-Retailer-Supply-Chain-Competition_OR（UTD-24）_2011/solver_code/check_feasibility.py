"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0475'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '10a85344400a608b9c0a9b1294606075029d7b7f57a91abd33b2de79c64ece4f', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '2e02399ba142d628b838f4657a96047692bb5fe8dc53a3b0dd672e047d973c9b', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'f88735e46b32cc0187eafaf574beb92f4e732e71067ff6345a752fab2cf0b793', 'cd389ec5b5920634ca9540198f5f015fe289f53a1906152b67fe3b14f1d2e823'),
    'real': ('iowa_spirits_competition', 'data_instances/real/iowa_spirits_competition/instance.json', 'eba0363ba84db76f784b817abfb0562e4758eaa7f72fc814cca36e6ee6982f3e', None),
}
REGISTERED = ('f88735e46b32cc0187eafaf574beb92f4e732e71067ff6345a752fab2cf0b793', 'cd389ec5b5920634ca9540198f5f015fe289f53a1906152b67fe3b14f1d2e823')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

