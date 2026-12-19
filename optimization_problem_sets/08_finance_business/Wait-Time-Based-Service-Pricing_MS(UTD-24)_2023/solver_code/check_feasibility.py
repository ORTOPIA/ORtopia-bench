"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0509'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'f3f0ea575d5ab9e100a0317674f12a52efa15774188a3b4adb084f9d3117f7e1', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', '39c93b9a0677335d4fa5afb1352ce0605fcdcf3cda591cf67bb1356d09219f03', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '181ef7f95aa52baee75d1cc95d732853921c1ac5a95b5cf84dae690b82e64fd2', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '8741839a23088ba61aa359ed984d2b79231d8c03528dba2ad562f0ef1f90c89a', None),
}
REGISTERED = ('181ef7f95aa52baee75d1cc95d732853921c1ac5a95b5cf84dae690b82e64fd2', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

