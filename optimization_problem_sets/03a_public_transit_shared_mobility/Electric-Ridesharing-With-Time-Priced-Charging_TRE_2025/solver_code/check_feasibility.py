"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0055'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'c84fc0437bd0f6d95233cf749ce06b3c2be89b59ae478d9b83a780ff8161f3e2', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '2682ad151fb50215520763cd4854d0e367bda6aa8d8808d77dbf2795015910a2', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '87e09d0bc89b17b02acff47cb78a72ecbdd88197290c7f5aec2cd40ce6c7b51d', '069b6d195df888bf937e77c79177f553258109b1c3768ae4e3027b2f28ffdb2a'),
    'real': ('P0055-CARTA-DAY6-SAME-CLOCK', 'data_instances/real/P0055-CARTA-DAY6-SAME-CLOCK/instance.json', 'f099c557655a2760732eba3267d55c443f9a5639bc6a9c7a245a35024a492102', None),
}
REGISTERED = ('87e09d0bc89b17b02acff47cb78a72ecbdd88197290c7f5aec2cd40ce6c7b51d', '069b6d195df888bf937e77c79177f553258109b1c3768ae4e3027b2f28ffdb2a')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

