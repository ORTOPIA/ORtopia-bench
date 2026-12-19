"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0437'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'eff6b353e6f2e85a37ce438fcec7808e12c7cda594e2c60a21e1c6b8e6b33a48', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '5427cbcd73e04dcf27175343c7b6d4045ccd474922fd965ef5885247d845258f', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '6db41690be92b2cd2eb92745507df65da8fe07f10761ba794ea777cc71a564c6', 'd63572e6bf93248ffa1c40e9c5e74ae0ecc5a8dfd3a3123eaa8313cda6ee5cc4'),
    'real': ('P0437-NAC-CBC-110', 'data_instances/real/P0437-NAC-CBC-110/instance.json', '5e8a771fe8432d89ee1ff0cb902f2b418cf8bceae1a53184a3b2fb0da85bd462', None),
}
REGISTERED = ('6db41690be92b2cd2eb92745507df65da8fe07f10761ba794ea777cc71a564c6', 'd63572e6bf93248ffa1c40e9c5e74ae0ecc5a8dfd3a3123eaa8313cda6ee5cc4')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

