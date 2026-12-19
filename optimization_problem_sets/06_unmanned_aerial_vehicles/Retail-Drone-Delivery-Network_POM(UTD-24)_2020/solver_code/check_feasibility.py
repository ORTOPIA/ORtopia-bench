"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0039'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'd75ebe744233b198515960cdc30a8be58a883da748f71352375b2c235afe5baa', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '174fb0a22ae95a4f5275613a4d556d9ae5b55c2698795d5f1abc0609e8c463c9', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '85a0ae1efb48b5bfb42830d362889fd8100ddc670e8b37f8ed7ee74ce96b8166', '579f2924119cdacc73dfb87a500ba650187b46b5f349bc3fb565b2639138f0bc'),
    'real': ('P0039-R2-ACT-RINGS', 'data_instances/real/P0039-R2-ACT-RINGS/instance.json', 'd669aee15e5448194f7cc268d1204f5968e7d8933d721ba5f81c3be025066556', None),
}
REGISTERED = ('85a0ae1efb48b5bfb42830d362889fd8100ddc670e8b37f8ed7ee74ce96b8166', '579f2924119cdacc73dfb87a500ba650187b46b5f349bc3fb565b2639138f0bc')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

