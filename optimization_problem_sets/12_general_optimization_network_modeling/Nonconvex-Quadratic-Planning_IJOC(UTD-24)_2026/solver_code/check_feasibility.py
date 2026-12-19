"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0197'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', 'f54f3952c76a61fd81ba6f32b25cf0ff89666f6d9de78778ca88f049c05f92cd', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', 'b5a91161146c671288d0decd26beb7e095c20f8d7c889cd9cdf4ece03e410937', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '507c87e110edc3b436ea0e66ec1cf33232a6ea2e2724d7781becefbe4e663820', '3742daa1f441ef7b3b9b0d9070104e1e909ce9f6fc4d73a8a3899dacf3eea01b'),
    'real': ('I013', 'data_instances/real/I013/instance.json', 'f5b594c5f4bcdc6fc955b046cf27c1faea9fb9d40fadc6c46637fc37238e4c04', None),
}
REGISTERED = ('507c87e110edc3b436ea0e66ec1cf33232a6ea2e2724d7781becefbe4e663820', '3742daa1f441ef7b3b9b0d9070104e1e909ce9f6fc4d73a8a3899dacf3eea01b')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

