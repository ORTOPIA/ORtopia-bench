"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0532'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'fdea0ccfe039dcec257ebb466f673263e61e889d91ad3fcf3ac87c7e1230b18e', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '104d6d2f62f08285129905f6dc465e3e8783c7b5beb89f23117df5b4c1a99bcc', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '5a92a7542f1ecd8b513925624cf18d8d7d6ab694c5a7f5f27e75757d531c9be4', '57621f9b42240584c0c7838032793d28aa273171660b2232213fcea84a0ee8cd'),
    'real': ('P0532-REAL45-R3', 'data_instances/real/P0532-REAL45-R3/instance.json', '5be91957f60daedfa90b46a6575cfeeb3f6a980a88ea679b9cb7cf5e3b984454', None),
}
REGISTERED = ('5a92a7542f1ecd8b513925624cf18d8d7d6ab694c5a7f5f27e75757d531c9be4', '57621f9b42240584c0c7838032793d28aa273171660b2232213fcea84a0ee8cd')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

