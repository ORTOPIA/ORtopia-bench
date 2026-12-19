"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0534'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '704d70037af0640ce4dfebae909bbb8b14a71daf03d414979f3414a863146d14', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'dc9788db7e844765cd88b6791ac4ec216188bc725fa66b28da917a63c42d78eb', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', 'bb4748b6e6878ebff5c6ae1c81dad8afc11c6a9d23962b0bd3a11fb1e235ce5d', None),
    'real': ('P0534-TSLA-CBOE-20230825-SEP01-PUT', 'data_instances/real/P0534-TSLA-CBOE-20230825-SEP01-PUT/instance.json', 'f8a10696501e725afcaba446a7e8f27513925c6a0dc128516ed610f3576b670b', None),
}
REGISTERED = ('bb4748b6e6878ebff5c6ae1c81dad8afc11c6a9d23962b0bd3a11fb1e235ce5d', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

