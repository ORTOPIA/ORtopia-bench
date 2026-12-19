"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0111'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '5d0646c60ae59d37ea968b6124c2a80410b34c73ed9302cee4a3d6a9b38d02b3', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '626d941642eaa7fbf72fc765ad8461d4e82dc87bb9a2edf58f02dc89a28541aa', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '5e3c6dcdab2c937d0e0be192280a760f9f605277487f7e57b68cb605122797cd', '22b3d0068a0a84db886633c71eca8f1838441c2b9f1d42e9516297fbb6e83322'),
    'real': ('P0111-TLC-202004-prebook-network-v2', 'data_instances/real/P0111-TLC-202004-prebook-network-v2/instance.json', '518a48be8f67a0aaa3221aa776d91f4ffbb595fff31f67c7d72f65461ba24d2b', None),
}
REGISTERED = ('5e3c6dcdab2c937d0e0be192280a760f9f605277487f7e57b68cb605122797cd', '22b3d0068a0a84db886633c71eca8f1838441c2b9f1d42e9516297fbb6e83322')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

