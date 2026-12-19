"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0168'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '0f088d4abf94c388219cb9e9deaf90871bbe6f3a778458997a7ca154f0202386', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '54ce7464bb7038854ce7b4656f8b7d6f28f338acde1279dfd2b828af4cc7389b', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '7ee78450b9be5c589724dbfca4f017dd0b63c925e1c5bdd667ca0ebc8f82ddaa', '22254ff899ac460b0ed8dd86483917463ccb9cd4da2c05da8ab9a6030db77399'),
    'real': ('P0168-October-Firm-Repower', 'data_instances/real/P0168-October-Firm-Repower/instance.json', '74510c567037219c27efd06a0ba850da2a769a9ab9cdcdf3004910ee4d715cc8', None),
}
REGISTERED = ('7ee78450b9be5c589724dbfca4f017dd0b63c925e1c5bdd667ca0ebc8f82ddaa', '22254ff899ac460b0ed8dd86483917463ccb9cd4da2c05da8ab9a6030db77399')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

