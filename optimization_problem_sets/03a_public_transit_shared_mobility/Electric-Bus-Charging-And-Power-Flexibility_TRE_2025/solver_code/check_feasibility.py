"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0481'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '90196f1e563c8e3251de1a427b8f68e38ee5393b9af4e2eecbc81ccb040884aa', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '35f2ca03205c53402cf3e6666cd5a0d3ccfa42bbc8dc7ca221992ca9e5faa988', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'a5e16ca2bf3ab9aaa1bd98cfba311721fb270b712a26a86ae0fa48e8badbf30b', '7c562ccd8aab2d571d52bfba4dc5869f03179a053f19ab5490233469121fd85c'),
    'real': ('P0481-BOGOTA-ESCRITORIO-20220328', 'data_instances/real/P0481-BOGOTA-ESCRITORIO-20220328/instance.json', 'db1e8fa48d13f3d966db38f8d408bb13cc3a0adfd0d084ac71e40c823ca180d9', None),
}
REGISTERED = ('a5e16ca2bf3ab9aaa1bd98cfba311721fb270b712a26a86ae0fa48e8badbf30b', '7c562ccd8aab2d571d52bfba4dc5869f03179a053f19ab5490233469121fd85c')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

