"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0190'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'ec9dde33bc0199c95ae1eb435088bc04c8516c4235fcdca50d5f57e8a4cb2e0b', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '83422a03cf425afe5bdfc4dd795a267f708efe94aaa2dfde4328b444ce72540b', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '419546b977c557a4b595d27e2eb4665081205dfe576ead761301a84084474f37', '1b77fe4776f7b20662f5d87549d6907eb38edc4cd12cd8da7095748eb9b7b5d1'),
    'real': ('P0190-CityArtery-Intersection', 'data_instances/real/P0190-CityArtery-Intersection/instance.json', '3a09bbc6bea63198dc32e8d9f78b8aa43f59a5922adca933087e3d9c7784aaf1', None),
}
REGISTERED = ('419546b977c557a4b595d27e2eb4665081205dfe576ead761301a84084474f37', '1b77fe4776f7b20662f5d87549d6907eb38edc4cd12cd8da7095748eb9b7b5d1')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

