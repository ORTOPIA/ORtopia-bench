"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0058'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'a7b4c9dbace632b13e95edb7b41d0992c027c848f234e95d3c027ab849b503e1', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '528ac95b75e73378319e36fe0f5dc42b24bfb0defc5d91378192b7f1e7c18d41', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '6404c68ae17206802b65d578d5d12d8b01f0168ae94f2f2455aed8897b843df0', '2e9bee7a02acf077e0b26cd1b3697a1abbb2a45677e9685df3ff95fbf5e31e20'),
    'real': ('P0058-TOP500-cluster-portfolio-CVaR', 'data_instances/real/P0058-TOP500-cluster-portfolio-CVaR/instance.json', '8dc59150d3d68370ef08048668a16b7fecf35781e120367b0375c50ec4dc26bc', None),
}
REGISTERED = ('6404c68ae17206802b65d578d5d12d8b01f0168ae94f2f2455aed8897b843df0', '2e9bee7a02acf077e0b26cd1b3697a1abbb2a45677e9685df3ff95fbf5e31e20')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

