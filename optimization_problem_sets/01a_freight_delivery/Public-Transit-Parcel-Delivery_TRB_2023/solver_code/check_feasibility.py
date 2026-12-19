"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0279'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '6548a59fbf9f9b2329575df789e185569cdb5260909ef261031a3c51bfd52c7f', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'b75bc09450023eff7e6c1ed275ac544c4359382c6007bb4428c8a13ed67bdbf6', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '558a9836511b9282719cd6fc8e1b6f34933e39fe29d1f7559b3abb00903e613f', 'daca512f1bf5b676ba976d411d678ab81387db78d00b188bf0dc824b6c5681d7'),
    'real': ('P0279-SP-metro-shared-freight', 'data_instances/real/P0279-SP-metro-shared-freight/instance.json', '32a2b662624118a33ef2136cdc10b363e3b094efb83c1eadc8f148daf21af0ab', None),
}
REGISTERED = ('558a9836511b9282719cd6fc8e1b6f34933e39fe29d1f7559b3abb00903e613f', 'daca512f1bf5b676ba976d411d678ab81387db78d00b188bf0dc824b6c5681d7')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

