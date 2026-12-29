"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0526'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'e67962c387940452e0472fe3ccbfbfa87e37132fc8282af5af71bf0c881e1a6b', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '7e7422e969e5b4270818fc87bcca7e4c195002ddb5783bc19d024cd941a65e30', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', '5eb02e780d46a6c2a6ba2f30560007df3798f69640faec39f95a93ff73b29be4', None),
    'real': ('P0526-R2-PGH-EMS-MDP', 'data_instances/real/P0526-R2-PGH-EMS-MDP/instance.json', '7c0b09596b592dd41c3a9d326fef734a136c163da80926f0900b179c0faedf25', None),
}
REGISTERED = ('5eb02e780d46a6c2a6ba2f30560007df3798f69640faec39f95a93ff73b29be4', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

