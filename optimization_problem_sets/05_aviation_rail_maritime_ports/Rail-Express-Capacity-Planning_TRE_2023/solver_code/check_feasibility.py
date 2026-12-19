"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0195'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f8f23cc2d16ac4cb30c1ab305ce4f34e9bd3cb74efbcdd5abac557c911a17a57', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '5ac34e98161e422b51762b06ace0fb649afb352988344b9aeff507d0f355a563', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '61a03d312ec1b32b4a2740b8d80b2ef32099ac54e399ff237ff8cd91b38046b5', '269cd24d23114f946961cb488c98fcb9e48390a41612b61dcf78d46ae876fecb'),
    'real': ('P0195-REAL45-R3', 'data_instances/real/P0195-REAL45-R3/instance.json', 'fe84a49436015849a2f2d9b5d1e88a7ff278749b25bb6008ffc4f9cb795aa017', None),
}
REGISTERED = ('61a03d312ec1b32b4a2740b8d80b2ef32099ac54e399ff237ff8cd91b38046b5', '269cd24d23114f946961cb488c98fcb9e48390a41612b61dcf78d46ae876fecb')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

