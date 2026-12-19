"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0176'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '87c76f88311717b5b0b278671799bb23a8a1f7566af86a1c417a1023e91cf921', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '7c9973fb321b85fcb848f6d256ace4128555076f366f760c237288cab069adc6', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'cb41650b5ec3e3aa9762075c4c2a9503a2d9764c5179acb0039306f83c8c1512', '245e2dd1e36a315f78bb3e6a1cee77ee9c8a81b33ee3a0489fe81f2efb4c8f77'),
    'real': ('I011', 'data_instances/real/I011/instance.json', '58d41a842089ab137434bb7a9f84efd652787a8abfaaf34b5e9e96c3d80f9050', None),
}
REGISTERED = ('cb41650b5ec3e3aa9762075c4c2a9503a2d9764c5179acb0039306f83c8c1512', '245e2dd1e36a315f78bb3e6a1cee77ee9c8a81b33ee3a0489fe81f2efb4c8f77')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

