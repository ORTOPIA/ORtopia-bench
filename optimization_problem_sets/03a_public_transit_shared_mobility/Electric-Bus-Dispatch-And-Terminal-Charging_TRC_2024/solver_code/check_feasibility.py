"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0114'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'cab290c3082714509d3f3bc2393fd03d891e4c69b024ab85cd7f9796b7b1dda2', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'ae6a47a14da3146ea89a92a27081f07a88a578664647b67608ae9ba191a897f8', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'f25dbffc1ad7f6252d9692ebe9bd8d244668375fd2a508d5c437415d3c2115c7', '61ec9e7c860661fa0a82f66e8ed0fe341cbbd878ee4de3b9b8d69db41644c354'),
    'real': ('P0114-REAL45-R3', 'data_instances/real/P0114-REAL45-R3/instance.json', 'bcf904d1a1fc780899bb1d4baf1d2578425e84faca0c6d10653be6ca3e229c14', None),
}
REGISTERED = ('f25dbffc1ad7f6252d9692ebe9bd8d244668375fd2a508d5c437415d3c2115c7', '61ec9e7c860661fa0a82f66e8ed0fe341cbbd878ee4de3b9b8d69db41644c354')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

