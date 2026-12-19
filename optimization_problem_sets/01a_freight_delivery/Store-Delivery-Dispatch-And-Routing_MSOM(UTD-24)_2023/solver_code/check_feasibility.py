"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0067'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f8e1cf53d077d4f383570dd2a41a5d4dbbeff96b746887f66484c500a2b4524c', None),
    'medium': ('I002', 'data_instances/medium/I002/instance.json', 'f8e4b5a30baa2779d09ba7383621b6acc899da589ae114f2b77564e25fec091b', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '2fe15a9bb5b9f3d8f4c27955e5f052e047478ba96d7900534dc9d95de85d44d7', 'f7c38cc6728270afb663a1232f1d1ceb1a7a54dac167dee38f2ed6bfc494e383'),
    'real': ('P0067-Meituan-lunch-AJRP', 'data_instances/real/P0067-Meituan-lunch-AJRP/instance.json', '0997b360db8aa7c2b11ae00a447dbba014928dd5e88d3fad9ed6e6372c069001', None),
}
REGISTERED = ('2fe15a9bb5b9f3d8f4c27955e5f052e047478ba96d7900534dc9d95de85d44d7', 'f7c38cc6728270afb663a1232f1d1ceb1a7a54dac167dee38f2ed6bfc494e383')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

