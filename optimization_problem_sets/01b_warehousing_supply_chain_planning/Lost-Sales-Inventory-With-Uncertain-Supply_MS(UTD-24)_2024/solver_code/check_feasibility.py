"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0488'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'e7bf110c502876e0a58fcb3ed376861fd80d466b548a9e3f228524d78c2824ca', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'eee63dd4cf41e3f6f0738f07168de6e0593ed6a6bed9817dae0abbb3ac5142ee', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'af1a10fd20093f42ed9b9a3118c28b557d5b59a89f1594074a5e951af5d89e4b', '7c0f8bb618f080e16fb614cd5eaa60e1b70bd1dd1a4197ff35b6e05dd5f4e5d3'),
    'real': ('P0488-calvert-major-oak-2024', 'data_instances/real/P0488-calvert-major-oak-2024/instance.json', '41253b27b6096bdbcd501b703b880c2c4f52db126b2372f0a4461bb67c2de880', None),
}
REGISTERED = ('af1a10fd20093f42ed9b9a3118c28b557d5b59a89f1594074a5e951af5d89e4b', '7c0f8bb618f080e16fb614cd5eaa60e1b70bd1dd1a4197ff35b6e05dd5f4e5d3')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

