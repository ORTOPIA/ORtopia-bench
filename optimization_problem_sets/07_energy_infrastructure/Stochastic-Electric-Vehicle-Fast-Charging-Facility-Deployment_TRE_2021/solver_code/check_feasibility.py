"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0493'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '1612665af07de288085adb30fe04f97704b00ae99af844a8748ddb6b954810d6', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '704ba059002e626f0395c71fe8bf41bb0fcb33b52143a391f2bd2e1e313812e4', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '83c6b61a64eea8cada49b7a992d232311b676c12d6a637e3cb2de0626193ebc1', 'fe54b6a0fafec876835ff787f8d92ecb12c4a8ed59834f3909f2beb4812a52d4'),
    'real': ('P0493-REAL45-R3', 'data_instances/real/P0493-REAL45-R3/instance.json', 'e9f9946b2d8080956f3b4c3e768cd7e75b0c65c8736c2b0cc7a69d40ea0d5aaf', None),
}
REGISTERED = ('83c6b61a64eea8cada49b7a992d232311b676c12d6a637e3cb2de0626193ebc1', 'fe54b6a0fafec876835ff787f8d92ecb12c4a8ed59834f3909f2beb4812a52d4')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

