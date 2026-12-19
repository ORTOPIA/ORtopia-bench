"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0453'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f4cf8c23605fa35aad7284b76ccf4510d1ac84655193c936278a1a40fb10ae5b', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '7647a010a139ad2d08d3ecae60269403d773714419d816b117cb2f43cc2c9b8d', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '91a187b485c67452738dddbb0d6dd78376a11daea6aee665cd5eaf4b6b21147e', '9cb72e07df72ed6d6d2f1db36dbb4ea44b5247a55101be1ac4ff954574f7f2fc'),
    'real': ('P0453-Google-Borg-first-hour-joint-admission', 'data_instances/real/P0453-Google-Borg-first-hour-joint-admission/instance.json', 'd39e6a2aac5f95aed26755565fd1c6d407958e92e7651dd90945e8795f4e5e00', None),
}
REGISTERED = ('91a187b485c67452738dddbb0d6dd78376a11daea6aee665cd5eaf4b6b21147e', '9cb72e07df72ed6d6d2f1db36dbb4ea44b5247a55101be1ac4ff954574f7f2fc')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

