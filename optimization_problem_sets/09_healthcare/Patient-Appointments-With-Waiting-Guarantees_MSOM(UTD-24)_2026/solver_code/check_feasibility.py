"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0023'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '5213de1195ebd6250372f240223e976b97aa46d64b8a1a60eb2558c5d4432014', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '9d30d7632ff991c6b701ea63db18823306ed803b08315cdcb72cfdae2cc93ac3', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'da6956863070f65744443f71aee2667ee49cab081d4e9d1bb84bf214b03a8865', '7482f2f0b280a618168ee00dc76fd10871677679ba8a63ea4a2d9b52f8f48fb3'),
    'real': ('I011', 'data_instances/real/I011/instance.json', 'b8c5ea29794d5fb7a27558de0f7e592f245278fe1acc4d6656f4c61284e52373', None),
}
REGISTERED = ('da6956863070f65744443f71aee2667ee49cab081d4e9d1bb84bf214b03a8865', '7482f2f0b280a618168ee00dc76fd10871677679ba8a63ea4a2d9b52f8f48fb3')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

