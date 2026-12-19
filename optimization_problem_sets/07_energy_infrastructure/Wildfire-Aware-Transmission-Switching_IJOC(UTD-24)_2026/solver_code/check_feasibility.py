"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0201'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'b051f42d1df051a153ae716dcb1d8b5002b69fe0f9b574a1b5a909f4f6a2b54e', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', '000c66bb4d7d31db7cdf391fb4513e9faec80e209490943b74dfd9040d07a73a', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'c18f907ef3f627b2c6e096490abc59675bc07553635c4b3294a146db517b9ed7', '50fe487bb1153b666f4ff7d1f84c51a9926d0c2a1c97dce05108601b3830e04c'),
    'real': ('P0201-Southern-Chile-Switching', 'data_instances/real/P0201-Southern-Chile-Switching/instance.json', '570ede208ca20d723469446bcc91885c6210972dc1f1d44d377c0aa51983a7e0', None),
}
REGISTERED = ('c18f907ef3f627b2c6e096490abc59675bc07553635c4b3294a146db517b9ed7', '50fe487bb1153b666f4ff7d1f84c51a9926d0c2a1c97dce05108601b3830e04c')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

