"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0472'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '0588c1bdd9c3f5c8127c55b20eb2df1335e6320346877fad88fba8143852ea89', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'd61879664bedbeed58dbc2c9b90062e742d5864c5e6297a1251de33966db658a', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'a45dd08145009a7576f24b098fd95b0c8caa52aed23216e8d82a860605342f07', '5d7a3a086d1799dfb360c6a0996977f9a96854f6767927b15bdc0cae7aecf838'),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '5047de52b48dcfe29ba438ec0cf6e89feca7eb32faba80bcf4f3c8494683cd01', None),
}
REGISTERED = ('a45dd08145009a7576f24b098fd95b0c8caa52aed23216e8d82a860605342f07', '5d7a3a086d1799dfb360c6a0996977f9a96854f6767927b15bdc0cae7aecf838')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

