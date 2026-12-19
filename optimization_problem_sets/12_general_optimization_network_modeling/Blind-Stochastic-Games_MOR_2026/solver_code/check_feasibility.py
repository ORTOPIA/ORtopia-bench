"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0538'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '1cf21b9470d5640fa4e9b38dbbb1e431795eb2fa1f405fecc655207e50547a13', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '0c5c527d9082adff92a5da6cbd12a742c05b459fb98231b62a69599c496a855b', None),
    'large': ('I008', 'data_instances/large/I008/instance.json', 'acc5aef57cd43dbbf24e060d332e4c3dfb92380afe46d1a89e0d11ec8dce733f', None),
    'real': ('IV-05', 'data_instances/real/IV-05/instance.json', '8b5a031a90aec5d0e574925453d7b5b9619f8e8ec495c416a8a992eb08e4fd67', None),
}
REGISTERED = ('acc5aef57cd43dbbf24e060d332e4c3dfb92380afe46d1a89e0d11ec8dce733f', None)
ROUTE = 'native'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

