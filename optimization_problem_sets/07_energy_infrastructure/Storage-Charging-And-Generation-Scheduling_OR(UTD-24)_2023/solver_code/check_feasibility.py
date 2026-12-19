"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0062'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '9eb478fa60110b90cf86ab364e4b2880770e2ba4a4468b91963e95244140beea', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'c727c65e9be97904133503a608adc1e7616df90e77d730d617d1fa0d14230f00', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '06b23f001af4c83acfa06db4c951b106fde53ee1bae25f2a7443823e9cdddd50', 'd66e6e93a00f29c403fe8b44849326177b0d15835345049790c269aee6994246'),
    'real': ('I014', 'data_instances/real/I014/instance.json', '35051310cb73dc030c506922699ab89f9304f93a982e53a93af4acab67fb1f61', None),
}
REGISTERED = ('06b23f001af4c83acfa06db4c951b106fde53ee1bae25f2a7443823e9cdddd50', 'd66e6e93a00f29c403fe8b44849326177b0d15835345049790c269aee6994246')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

