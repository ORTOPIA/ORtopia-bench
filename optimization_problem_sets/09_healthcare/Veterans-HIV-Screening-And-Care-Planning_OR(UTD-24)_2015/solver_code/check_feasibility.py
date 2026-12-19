"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0172'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '7f06c4ddc577ffe4e8ba32584ddf12efc6a82f3455bdc39aa1451e7c9d7bf650', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'd9eadd92313277b8ab2eeb598190720deaeff233667ac047a297d1031dc3d14c', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '2290a279bedb48b6eb77b10e36c36cef784411336daba9dfc8178e9b6c35ff8b', None),
    'real': ('P0172-ATLANTA-2012-CLOSED-COHORT', 'data_instances/real/P0172-ATLANTA-2012-CLOSED-COHORT/instance.json', '004944fa9459045394cd8caac776c9e83ada4448cabc1cfaab514ca5217ed587', None),
}
REGISTERED = ('2290a279bedb48b6eb77b10e36c36cef784411336daba9dfc8178e9b6c35ff8b', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

