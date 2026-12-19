"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0322'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '19db208d3064518db7fe4c03706df9e40a89eb4c69f61868bcf0d38fe31229be', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '6c8a1609a4e9f27ae3c1a53c36f0323b2a20d4bdbbc8779d3a85bd423220aa68', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'dd386fa5cdd2c6e57190a3a4ed0d3024bc9e416af8676a76bc8265eff1fa415b', 'aa2a42a2a26fe3e4ef93ca2ca40548a161a6251b8785473fc2e890b956da0869'),
    'real': ('P0322-Tainan-Relief-Fleet', 'data_instances/real/P0322-Tainan-Relief-Fleet/instance.json', 'd3f54d910342ce55f675abd260051d1cfa6d138d39cf8b2e20d9ff1213c58ce4', None),
}
REGISTERED = ('dd386fa5cdd2c6e57190a3a4ed0d3024bc9e416af8676a76bc8265eff1fa415b', 'aa2a42a2a26fe3e4ef93ca2ca40548a161a6251b8785473fc2e890b956da0869')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

