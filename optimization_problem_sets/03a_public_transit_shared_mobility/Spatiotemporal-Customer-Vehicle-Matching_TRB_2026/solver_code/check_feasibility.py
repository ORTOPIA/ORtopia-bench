"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0500'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '098eb2ece91e02f7accea2ae49b7573c22137dfc73928dfc304f6df05b1778ef', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'bcc5f7b00a145b45abf68dfaf969a5dcf54ee5b46908c7ecd87ee31685f1c025', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '036fcc093a02c652ae8bd38c8e7025df53a7253ac0327cab8ca918af5771cf7e', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', 'a94d591a340bfe778c35a2793e18fd436f5c6229f6b2c14bc87596632fda8f9f', None),
}
REGISTERED = ('036fcc093a02c652ae8bd38c8e7025df53a7253ac0327cab8ca918af5771cf7e', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

