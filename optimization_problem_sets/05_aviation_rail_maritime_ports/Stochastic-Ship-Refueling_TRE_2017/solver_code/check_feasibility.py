"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0525'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'c69c29c7938b3c66371f09c0033387c844bb615e8320784989f88cb5c4180622', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '5c898d23a836a92d9a93d066661b07905c725aef14d336f6ac20b3a38ace1716', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', 'c2bdd2f9c51a56352e730d204dd1abb5be8d9d367df172ea87ce5b7df6ef8a30', None),
    'real': ('P0525-FAL3-14Legs-MGO-Markov', 'data_instances/real/P0525-FAL3-14Legs-MGO-Markov/instance.json', '7ca6e917d30b00ac391853526c18ef208e194342ccaecbca7ca47dc6bc246ab6', None),
}
REGISTERED = ('c2bdd2f9c51a56352e730d204dd1abb5be8d9d367df172ea87ce5b7df6ef8a30', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

