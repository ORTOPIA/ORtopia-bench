"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0015'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '0c06485cceccb099f15fc8da65634ca9545fa2f3919cecb0763304b9e7149a3b', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '6d44971d1c2521122a81c83df7ede0a6301aa74ddc9c4f833e79cfe2046d4d61', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'f3a66974494840bdce15efb3f31b34c5cccd0c0415583fca11435accaa52ee90', '4363b888dea444bf61549a4c41eda829114e014c3a9184c839f9a16cb35ad544'),
    'real': ('P0015-GoDurham-Friday-peak', 'data_instances/real/P0015-GoDurham-Friday-peak/instance.json', '1b06eb89d1ba9b4c4dfb94126edebf467c4825b6c3515451b4890ff998abcc19', None),
}
REGISTERED = ('f3a66974494840bdce15efb3f31b34c5cccd0c0415583fca11435accaa52ee90', '4363b888dea444bf61549a4c41eda829114e014c3a9184c839f9a16cb35ad544')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

