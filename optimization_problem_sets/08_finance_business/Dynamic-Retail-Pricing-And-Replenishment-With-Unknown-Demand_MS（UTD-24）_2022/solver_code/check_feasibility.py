"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0465'
CASES = {
    'small': ('I003', 'data_instances/small/I003/instance.json', 'd28ce85bee8de11449456f00e6916df11eeea7dae60f1f966b8b9b191cad773f', None),
    'medium': ('I003', 'data_instances/medium/I003/instance.json', 'd140fd4806b935e48585309b6e483263f340ee08bfda5fbdc8b00519bf56bd4f', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', '909d25b13e6ccc4240ed343c107b8d5bddc29a87f7cf336b03c913b8ef136d67', '5bdf889628b86abcac17d651f4a9a8273af54f93c191db74d45e03d177316c5d'),
    'real': ('P0465-MarkVend-Analytic-Feedback', 'data_instances/real/P0465-MarkVend-Analytic-Feedback/instance.json', '25b50e2f58b6fabe87c2370a02baed9678d30b16435f329cf7c928318b10ddea', None),
}
REGISTERED = ('909d25b13e6ccc4240ed343c107b8d5bddc29a87f7cf336b03c913b8ef136d67', '5bdf889628b86abcac17d651f4a9a8273af54f93c191db74d45e03d177316c5d')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

