"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0006'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'ac55b7a2c03056b3fde843cd0412a098162ed1ab8eb9be6cc6967444d52a289d', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '05ab01666c569fe391a7d0e4db61172b2f09cadb365a68533c8420052f570959', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '2517610d51d9fc42b8e93002bd22f1af775a230239c97b63a70f41e97c897fbd', 'db4e6f30099e8e0f9c9ffc562cbd31a120c88703aa85039384aac43204d2f1b1'),
    'real': ('P0006-Mediterranean-Harvest', 'data_instances/real/P0006-Mediterranean-Harvest/instance.json', 'a8356c6ccc246abbb554cc4cb61bc0483ae48cb24b54a7c0ec0dc07bc526bae4', None),
}
REGISTERED = ('2517610d51d9fc42b8e93002bd22f1af775a230239c97b63a70f41e97c897fbd', 'db4e6f30099e8e0f9c9ffc562cbd31a120c88703aa85039384aac43204d2f1b1')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

