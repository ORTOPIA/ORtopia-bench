"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0530'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '3f5be855df9c11be6a0c5eaf8addf7e30ba60d38c57222eb320d5c78d620de04', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '363eac35dacb3155bd99eb34e3dfe9ece304de18d73a0f67dd069194c4d870ee', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', '169caeade268523e1ff14caa5f41016d69e9eb3da7a374b21db4d8e2994cee86', None),
    'real': ('III-06', 'data_instances/real/III-06/instance.json', '25d8c7ab25005753bdf7199aba854dbbfdc3ba5b2ca9df2f418e1b405ff43354', None),
}
REGISTERED = ('169caeade268523e1ff14caa5f41016d69e9eb3da7a374b21db4d8e2994cee86', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

