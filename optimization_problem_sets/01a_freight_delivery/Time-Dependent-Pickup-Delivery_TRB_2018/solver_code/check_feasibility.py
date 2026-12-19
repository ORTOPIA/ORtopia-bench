"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0415'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '70f60483429955d4d3b352353d86fd7f30614c310026baf9011aaa61010fde08', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'febaf429439862327080adb653153b38ec736156773144205df8f1164851e8b2', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '5a822453a5e26231dab1770b07fc6969abe8c5c71655e4c7d9c43e8c0e193388', 'd7d34f6f71cfcc85817b8f669ae82460be26568fdbd79856feb6908cbbf07c35'),
    'real': ('P0415-Meituan-district1-24-orders', 'data_instances/real/P0415-Meituan-district1-24-orders/instance.json', '072b1eba714c0002d51a4597e1e47b9a28172dcccfd1b6c139350a89314c7f27', None),
}
REGISTERED = ('5a822453a5e26231dab1770b07fc6969abe8c5c71655e4c7d9c43e8c0e193388', 'd7d34f6f71cfcc85817b8f669ae82460be26568fdbd79856feb6908cbbf07c35')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

