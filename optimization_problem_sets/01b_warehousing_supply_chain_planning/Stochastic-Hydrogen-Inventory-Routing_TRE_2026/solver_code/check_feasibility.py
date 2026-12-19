"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0501'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '406b0ec6bee2ff38aa1e0c0ee023933ad1ab58980443c538255216a62e197f5d', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'a86b129052488e4a66e135a7a112b3a4ed49458f2527ae63ddc92bfb36b58881', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', 'a83945fa5d3544e9cbedeb34433b4ffe7cfbff4bb4c1ce2a4dde205013e21d83', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '9b8a2f7abf711dfabdbf38520ca70c6ec340e0f4700049ac4031b1ce35473d46', None),
}
REGISTERED = ('0007bbe83ef0be316b51f79d9ef6ca4a229a7d7f35626204a10e35c60658f585', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

