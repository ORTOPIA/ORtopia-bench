"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0443'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '5338947a91a464c2d885f435752854d32fe23ce270062239b24875bdc351cc38', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'e8f67fb6ed62e318b1239e14609eb482dcafe94ae2bbe037de4abc7d2f39f3d9', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '41a3a495220d948bc4445018678726c476bb413e682cf2c8dd36d7ff9e0a11f2', '2ad507f426b6885fd226d7eaebd1931aa4c69c4112fe9db868324c94acd336cd'),
    'real': ('rhine_service_choice', 'data_instances/real/rhine_service_choice/instance.json', 'dc2c53f651f5e88acc398a92397a5b2c7da00ca8b48031702c25bb06250464f5', None),
}
REGISTERED = ('41a3a495220d948bc4445018678726c476bb413e682cf2c8dd36d7ff9e0a11f2', '2ad507f426b6885fd226d7eaebd1931aa4c69c4112fe9db868324c94acd336cd')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

