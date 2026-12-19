"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0008'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '21cadc578ea8b9274d575c9cea4b81fb02d8e8fe009d944ee946d734b90db608', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '8c25be689ce58c2ce72a85a1d95dd07622ad285398473f1bc7e476926ca301e1', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '97360baaca8a6af5e0d64b071dd1c8eec499489daecf215e631883dc19d04fa9', '2af5be6159de5bf789fb29747032a64afc816b60cb90d9f6913aa62b7252639a'),
    'real': ('P0008-NHLS-TAMBO-5YR', 'data_instances/real/P0008-NHLS-TAMBO-5YR/instance.json', '069b14bf79782ea791bfa2fc92df30150e5d261541345aba0d3f71d3fa0d58e3', None),
}
REGISTERED = ('97360baaca8a6af5e0d64b071dd1c8eec499489daecf215e631883dc19d04fa9', '2af5be6159de5bf789fb29747032a64afc816b60cb90d9f6913aa62b7252639a')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

