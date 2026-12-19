"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0079'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '4bc39b267f63d73507e230a84533210eff1f59367a394ed49418c97165347af8', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '8df6ef5efb6dd9db2fba127c0c26a7652199f179c65748c07bc723fb833bcc20', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'da21c80642ca366490842bf0f97269769eccb2f71ca7ef4f9463b4913047474b', 'e371aa7f6d2d9b6a48f021d41215a1ecaefa31fe11ca27678b97fbede582b8a4'),
    'real': ('P0079-REAL45-R3', 'data_instances/real/P0079-REAL45-R3/instance.json', '66f8776ceeb2e395fc655a45091274a07e815139698b881adc3b95ed3bb8aba8', None),
}
REGISTERED = ('da21c80642ca366490842bf0f97269769eccb2f71ca7ef4f9463b4913047474b', 'e371aa7f6d2d9b6a48f021d41215a1ecaefa31fe11ca27678b97fbede582b8a4')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

