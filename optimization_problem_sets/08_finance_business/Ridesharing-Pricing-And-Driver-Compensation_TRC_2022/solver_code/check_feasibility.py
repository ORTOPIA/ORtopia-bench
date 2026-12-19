"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0115'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'fe357ee40fd7a5c0241f2929456c6bf50adf86bc062d823ba87dc7f502cf533b', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '28071aecef18543764f2552536abd3ef35650813a2f353ce4a77d17f8e5bf08e', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'd356e643d62052c5f9dbd68ef955392b77341eaf26490ead3e47014636e1797b', '46455c01723bfaaea2a43c00b4ae6c77f2a41901383e5186664e8976974025b1'),
    'real': ('P0115-REAL45-R3', 'data_instances/real/P0115-REAL45-R3/instance.json', '7f4a365802a70b73e7242b39b81aa3b2f149c4dcb1030bc6c36eef25d7fa649e', None),
}
REGISTERED = ('d356e643d62052c5f9dbd68ef955392b77341eaf26490ead3e47014636e1797b', '46455c01723bfaaea2a43c00b4ae6c77f2a41901383e5186664e8976974025b1')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

