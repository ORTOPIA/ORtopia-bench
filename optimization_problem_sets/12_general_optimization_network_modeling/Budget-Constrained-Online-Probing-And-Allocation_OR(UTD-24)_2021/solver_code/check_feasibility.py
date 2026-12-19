"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0458'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '9fd246d65900465f4199289b58218922b5716d8bd34d828feb6fd46b2a38e596', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '182d3060265f80bd8b081a620f41bf33af516a7b303af325ea10af43cace5a9c', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'a56e58a72c131d37db2811842630291794377c8a5784beec92452306b1444119', '8d095d6b2bdd6cc24dd98171372003227de78c829b29baf21874c68ea82a5403'),
    'real': ('uci_probing_20261208', 'data_instances/real/uci_probing_20261208/instance.json', '5dcd46bd551ec4d626002480aa4bb753190dc4f60877481cca02c7159ce8ca41', None),
}
REGISTERED = ('a56e58a72c131d37db2811842630291794377c8a5784beec92452306b1444119', '8d095d6b2bdd6cc24dd98171372003227de78c829b29baf21874c68ea82a5403')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

