"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0095'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '291d3de179ce7c51effd0037fdfebdc2f6a15ba8181a01d9c58be78269cf6ca1', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '922612536b24b1362c843db5e13e0ab085335fc9824b1d8087e3e2d7a1c864f1', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '923f55a2d15cfc66565cb951e775607d0a6b923edd00255dacf43b29e2cb4f89', '2f1362b6c036f25bc80525393f1a12334fa00ac3ff70fcaed309c4f4caad3fb5'),
    'real': ('I011', 'data_instances/real/I011/instance.json', 'ef3524f208fdc129dbc1294737b7f41370b5c0db6850f295641b44338998685e', None),
}
REGISTERED = ('923f55a2d15cfc66565cb951e775607d0a6b923edd00255dacf43b29e2cb4f89', '2f1362b6c036f25bc80525393f1a12334fa00ac3ff70fcaed309c4f4caad3fb5')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

