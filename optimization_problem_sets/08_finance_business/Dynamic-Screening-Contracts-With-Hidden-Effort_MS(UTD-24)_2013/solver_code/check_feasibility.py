"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0510'
CASES = {
    'small': ('I002', 'data_instances/small/I002/instance.json', '84d5c3922e01d5c174ff53a11efc98f45f430e089ff6e21edc5198b2a222a3de', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', '0d6746dffad5c95d6ca035c1f3a050ebba566c37bdbe08e9b52022b4555e592c', None),
    'large': ('I002', 'data_instances/large/I002/instance.json', 'b7f8960b52584de06927155875c737c453fac2c66749dba9bba907974eae085c', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', 'd9a9b02c3ec8dc6e14ff734f91e57db6b4806481f77818206e1c412bc8601c02', None),
}
REGISTERED = ('b7f8960b52584de06927155875c737c453fac2c66749dba9bba907974eae085c', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

