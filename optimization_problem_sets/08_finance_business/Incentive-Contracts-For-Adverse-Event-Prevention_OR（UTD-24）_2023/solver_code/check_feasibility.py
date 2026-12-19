"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0508'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '1d4db7f7709c6acb485d10ea0d4f5098ecc809c6ff24377c5a0476616ec61bca', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '62293ce10e66eb53fe1c3bfdc7a398c16505429dc5c6c830b013cd05f733c75c', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'eef03393cff7162905e3b8173155f25eff229479bf89cf38b16ae60e030508a8', '04d106d68defbf487800c092475a21eb998c2eb29ba545f9578aa41d08acc6b4'),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', 'bb56e6f7ad7a0376e2fca8884e441d22da7e840d34dd507bae0e2a2f8d966a27', None),
}
REGISTERED = ('eef03393cff7162905e3b8173155f25eff229479bf89cf38b16ae60e030508a8', '04d106d68defbf487800c092475a21eb998c2eb29ba545f9578aa41d08acc6b4')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

