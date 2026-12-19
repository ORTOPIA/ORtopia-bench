"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0524'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '345872959354f0251c412a1d10e6a86fb439b8e26ae93c6d33d688cbf7649d43', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'cf153dcf09e5ea4c25034b060ea75a46a4636fb6709f7d40dd373923170b987c', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', '59b40ebba7e6dad55eefee68980a7f239b772737732f8e0a5030591f4d7279cc', None),
    'real': ('IV-04', 'data_instances/real/IV-04/instance.json', '63a5a7a001d53f5ea3b0beecb845e2b17dfd1ae030e9776fa0afeaa428691533', None),
}
REGISTERED = ('59b40ebba7e6dad55eefee68980a7f239b772737732f8e0a5030591f4d7279cc', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

