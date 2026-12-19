"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0059'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'd872d6b1573d30ab35ff3c509526797a86d47874f41fba5daf8c6fc6a8bb1d03', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '2b37d0e773fc4a185076051c6b81af35eebef7cfec1c2dfe2d7cc58881c52ec2', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '823837e803ba334b6005cc00daac63af66d53d86c9c4173246939829646d13ec', 'd12c8c96ab2012414b5590d43e73fc98c209682252b7421fdf01f7b69a20f3d2'),
    'real': ('P0059-STOCKPORT-CHESTERGATE-20', 'data_instances/real/P0059-STOCKPORT-CHESTERGATE-20/instance.json', 'ffc78787d1891ab2eaf8af601579e1395f09c1bd8b679964f5f66fa3776657ff', None),
}
REGISTERED = ('823837e803ba334b6005cc00daac63af66d53d86c9c4173246939829646d13ec', 'd12c8c96ab2012414b5590d43e73fc98c209682252b7421fdf01f7b69a20f3d2')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

