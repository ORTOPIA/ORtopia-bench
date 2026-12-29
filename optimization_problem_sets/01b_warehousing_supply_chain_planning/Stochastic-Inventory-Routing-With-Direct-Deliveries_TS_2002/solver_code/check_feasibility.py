"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0492'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f6fb0b0f821eeedbf1fb0e7997c943a32929c414bf51d0003a76f576ed71ab5d', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'd7f652947a7f3a9c37eba7b4713b01fdf44be92b9262c62b697873c7497f2b84', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '3eb07e751f08653013646eb162100d743a0efbc02fbc434d940a0ca0241d8730', 'd388c561fa90319605ac82cbb3bd56777477f260b4f5fd36d42047d4d99c19c7'),
    'real': ('air_liquide_direct', 'data_instances/real/air_liquide_direct/instance.json', '61e5d9d097b4e6d527cf161939d946692a160ffa4d4583878d4a66070064a77d', None),
}
REGISTERED = ('3eb07e751f08653013646eb162100d743a0efbc02fbc434d940a0ca0241d8730', 'd388c561fa90319605ac82cbb3bd56777477f260b4f5fd36d42047d4d99c19c7')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

