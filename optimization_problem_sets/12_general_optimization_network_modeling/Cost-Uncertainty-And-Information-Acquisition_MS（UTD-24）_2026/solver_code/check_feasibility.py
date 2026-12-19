"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0044'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f963dbb079bc3b10cce2d2ea76627f655046c615498ebef0647054733865ee5e', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '337bb9ae2a8cc0fb98829f4df3a3acd7401bbc84120cf1a3c70ed7c423abe78f', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'ca22b35aff40903ab4e1167590a14027019742211313883c64b3f83f024e53bb', 'cb325ba0f3116c5bafe0b7173291f7d3e4b831d01c31f91166b3aea7fefdfc56'),
    'real': ('I013', 'data_instances/real/I013/instance.json', '16a24250baeef7569ba5a24834dbb7129a87a0541eb52bc698260d57cf2e0ac0', None),
}
REGISTERED = ('ca22b35aff40903ab4e1167590a14027019742211313883c64b3f83f024e53bb', 'cb325ba0f3116c5bafe0b7173291f7d3e4b831d01c31f91166b3aea7fefdfc56')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

