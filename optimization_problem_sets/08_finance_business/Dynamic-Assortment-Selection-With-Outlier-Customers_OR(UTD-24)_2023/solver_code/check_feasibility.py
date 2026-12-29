"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0469'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '2c1f589dd1635896775cc6085d6a3ff63d063f066d4129a62c7c0cafc4d0f571', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '1068e9e135cace143ebadbaa9346939890703ed37163577d3be9ba8d5ebaad0c', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '8ae868a4eb61a29570dc8207406df4b88647c3eccef2d8014d079095a4b70067', '102d595b9e5d777a927b237912127e6e480fad0f5eefc22ba75f23f8ecda6b87'),
    'real': ('field_case_20261207', 'data_instances/real/field_case_20261207/instance.json', '2c0042379ad4125c28a97a3571cd78b29bf4b10ee4aac3497b15847791707ff4', None),
}
REGISTERED = ('8b62a06ab54346fa792f192ddb6912e9b57ff63c6d4983ff36dbdc16b10167c5', 'b73c0bdd66c86633fa9d208160467af83827e695e4e564e4d3eec759b7e9fc76')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

