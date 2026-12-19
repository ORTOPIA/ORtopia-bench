"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0012'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', '8bdcc2eeef4ebe7a47b32867c115a782eacacb8b45b2739493408f04b0a5148a', None),
    'medium': ('I004', 'data_instances/medium/I004/instance.json', 'df1f99e6061bdd8e8b6e5bb7c43508422e95420c8550c88bb60e97f5274a0719', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '80c5540fb67048b7a58699c9212e4721c9092beb96bc672b840e59b4238238b1', 'b36a9573a6ab14ca92e099cfe134409125904914d6c817c5420285132668f4e7'),
    'real': ('P0012-Ontario-one-recovery-pair', 'data_instances/real/P0012-Ontario-one-recovery-pair/instance.json', '9b3a5316e89ac8619d77171a8aff7257da464e5157b1568a460625f0ff20db64', None),
}
REGISTERED = ('80c5540fb67048b7a58699c9212e4721c9092beb96bc672b840e59b4238238b1', 'b36a9573a6ab14ca92e099cfe134409125904914d6c817c5420285132668f4e7')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

