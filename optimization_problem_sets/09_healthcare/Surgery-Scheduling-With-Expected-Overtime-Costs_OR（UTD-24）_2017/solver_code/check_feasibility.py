"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0181'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f49f9f764a432b0333c3e9fd54755da288d6c6879af8067e16098590cd36b2e9', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '2c6a5c7d8048d3bb69e0d185bafbb7a8c8402cb2d7ce79ecf77ff3952491e25c', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '0cf436038a9c6ecf288e3a9dce9960153dd071e39159e3111a2faed9822ef3d1', 'df11efd59cf0fc50c3022ddc010b3f5f2e65d70e174c14dad539bb060ce3c644'),
    'real': ('I011', 'data_instances/real/I011/instance.json', '32fce641219b9817a44381480619ff3d6a71d4426eb7a07f0653c38fff08886c', None),
}
REGISTERED = ('0cf436038a9c6ecf288e3a9dce9960153dd071e39159e3111a2faed9822ef3d1', 'df11efd59cf0fc50c3022ddc010b3f5f2e65d70e174c14dad539bb060ce3c644')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

