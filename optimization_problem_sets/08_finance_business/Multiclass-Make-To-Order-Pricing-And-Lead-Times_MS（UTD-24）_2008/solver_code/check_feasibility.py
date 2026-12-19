"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0485'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '651e003a8bc0d884fd6ec8e45f0505b21fa57bdf913b836c74ec9bf8bf2cb1c0', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e6730a266e12ba0039882cbcd3b336727287aa0d3b4e0aa7301818b5443db9ea', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '292c83b5ef2bc2e30c64675bb7e508df1f3353f761f901e72668d8eb71677faa', '260f637b2dcf3bdd73737d7188a4099b6f4112990fbef0060d96b2cdb52af9dc'),
    'real': ('contract_milling_workload', 'data_instances/real/contract_milling_workload/instance.json', '7dcf20c2bb0824c1805eb6fc45260a722734945c4c2a30eb4debaa1d665755e2', None),
}
REGISTERED = ('292c83b5ef2bc2e30c64675bb7e508df1f3353f761f901e72668d8eb71677faa', '260f637b2dcf3bdd73737d7188a4099b6f4112990fbef0060d96b2cdb52af9dc')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

