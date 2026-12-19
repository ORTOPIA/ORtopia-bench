"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0474'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '012e9bb530e832cb4d141cf2d54e343a82d0977cef0f83aadadc6d27643ed177', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '62b7d4fb381b9d7325165cf187060d098c60e367ca6cff40e91058c98ff8c736', None),
    'large': ('I003', 'data_instances/large/I003/instance.json', '1b5e68fc1d04d6ba8f12c3638ee91edd801e809d1ca363d8b8f8e488101c650f', None),
    'real': ('empirical_01', 'data_instances/real/empirical_01/instance.json', '63989f63b841c7aee77ad8affaa8b4fa1d0812c4007c7efdc9177a846b303dbf', None),
}
REGISTERED = ('1b5e68fc1d04d6ba8f12c3638ee91edd801e809d1ca363d8b8f8e488101c650f', None)
ROUTE = 'cli'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

