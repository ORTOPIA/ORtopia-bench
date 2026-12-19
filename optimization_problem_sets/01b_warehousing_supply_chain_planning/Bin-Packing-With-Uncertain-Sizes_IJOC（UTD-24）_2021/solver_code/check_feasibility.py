"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0029'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '46c7b6d1e367172dae53b1610683d23d714fa6be5687dbcf62b5ce309817a97d', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '42b0029fec3a44f91de60a7df37b1510fdba48b60e656dbcaf20babc0351ef45', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'a9e88546ad84112e64e2b7a625caaeb58d86a50fe5980a7fe73c452fe3bc4d01', '90685aec8f16f6d7b45812d227fecd0b39992a9cdf322727f269aebc439dec05'),
    'real': ('I013', 'data_instances/real/I013/instance.json', 'f0d9ba753fd29837989e9fb30922a57c35110a3e5176aa25d1fb1799aef47019', None),
}
REGISTERED = ('a9e88546ad84112e64e2b7a625caaeb58d86a50fe5980a7fe73c452fe3bc4d01', '90685aec8f16f6d7b45812d227fecd0b39992a9cdf322727f269aebc439dec05')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

