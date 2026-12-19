"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0436'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '6661e042f23fe3c0f672000b083c2fab601cb6e6c195f45efa7f64891223d8df', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '6533f05d5edb7798cf81d16c27154d376b88979309748f346f99971b9ceab557', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'a4124d91663e8ae4e10f65c87c558a598136b4fe4e6f40692d30260587504dae', '54559eedf08899be6a113d77fbb1eb7003bf1ebee5bef779347c62a7b636fa64'),
    'real': ('P0436-CINELDI-20180101-8H', 'data_instances/real/P0436-CINELDI-20180101-8H/instance.json', 'c7521b0b88626c610289d71bd5110254f22b6c7eaa89e84bb333df2c95e63947', None),
}
REGISTERED = ('a4124d91663e8ae4e10f65c87c558a598136b4fe4e6f40692d30260587504dae', '54559eedf08899be6a113d77fbb1eb7003bf1ebee5bef779347c62a7b636fa64')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

