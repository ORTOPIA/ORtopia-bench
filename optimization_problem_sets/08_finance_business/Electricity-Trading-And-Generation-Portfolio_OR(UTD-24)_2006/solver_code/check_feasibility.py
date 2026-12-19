"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0169'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '1de70fede061477776c4278fae3ed854ac91737aadf0988da7d578c45cd30808', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', '44b9e424ff2dca309851dc646a020bff7cfc86ecbb1d90d2fb77670acd116bb5', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '44c15fdd1b2463fcc1d43d47322c018e7ca3e8cf26acee5afe14073724772cf6', 'ddbd31740282b923cf34f7d8cb5f5b88a6efc226bacb86e46d1280d732d660e0'),
    'real': ('P0169-Carville-four-full-weeks', 'data_instances/real/P0169-Carville-four-full-weeks/instance.json', '79c31eca27e610abfd6a6d5ac4d0927ff45823349e83ac0db4a2bc9b463ce595', None),
}
REGISTERED = ('44c15fdd1b2463fcc1d43d47322c018e7ca3e8cf26acee5afe14073724772cf6', 'ddbd31740282b923cf34f7d8cb5f5b88a6efc226bacb86e46d1280d732d660e0')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

