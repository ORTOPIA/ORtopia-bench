"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0469'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '0990695c061dbdb65ea6cb9f52446328c3f67fa6bc9bbcd8b00c55f5d3e40e49', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '4b4ddc46b526e5e6a907c89a118e97c513fa1c9b741b9d4e5ba74c2397732358', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'f8ddc7991376ce02b35aa72a3cd9746d801748a278b4105bbf654df1eb510180', '102d595b9e5d777a927b237912127e6e480fad0f5eefc22ba75f23f8ecda6b87'),
    'real': ('field_case_20261207', 'data_instances/real/field_case_20261207/instance.json', 'b08dcdd69b06e2274ec4634b1e89c7e6dab3f7883dc1827f6569830893de6c19', None),
}
REGISTERED = ('8b62a06ab54346fa792f192ddb6912e9b57ff63c6d4983ff36dbdc16b10167c5', 'b73c0bdd66c86633fa9d208160467af83827e695e4e564e4d3eec759b7e9fc76')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

