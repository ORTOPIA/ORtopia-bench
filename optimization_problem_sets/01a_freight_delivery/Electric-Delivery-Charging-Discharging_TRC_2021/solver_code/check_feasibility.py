"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0363'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '34ddae27176e66007cf9334ae6706830f4cd18f4481c072931a18033b9f84b8d', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '00250082365e499c4a1da61171a34ada3ce5dbabd616484a514923dfa08ed9ab', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '9b538d980dac9faaf6b9763165cfcac907afb564cf30c0f565ddf86fd07bf9ff', '2bbf0cb3f5b222bd25b13f8815cad6b2c2aa29f8cf1780ee5f62826e93da0cfa'),
    'real': ('P0363-ORTEC-GROCERY-V2G-689', 'data_instances/real/P0363-ORTEC-GROCERY-V2G-689/instance.json', '5fe157136799da8a01b7ab576a14d0a9383b40e958cb09def7b73d2eb9309d5b', None),
}
REGISTERED = ('9b538d980dac9faaf6b9763165cfcac907afb564cf30c0f565ddf86fd07bf9ff', '2bbf0cb3f5b222bd25b13f8815cad6b2c2aa29f8cf1780ee5f62826e93da0cfa')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

