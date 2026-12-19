"""Validate a candidate against the selected input. Exit 0 accepted, 1 rejected, 2 incomplete."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PID = 'P0348'
CASES = {
    'small': ('I001', 'data_instances/small/I001/instance.json', '557f5a0c17ccc468c62a0759aca9c8926cd385c29a1a9fbb0d84f4801496037b', None),
    'medium': ('I001', 'data_instances/medium/I001/instance.json', '78080103975a1b6bfc38d12010092aecdc93629effe324469436fb4c2b64f69f', None),
    'large': ('H001', 'data_instances/large/H001/instance.json', 'd9c0e6134bb0e8697a68a46665d2bbdfb2ecdf8c890f8af65d54be3eefb1a7d9', '97030c06a56538efb3243d86b6c2ac3dec37e13f9a19fc6e180163311e8f893f'),
    'real': ('P0348-Goettingen-Saturday-Optimal', 'data_instances/real/P0348-Goettingen-Saturday-Optimal/instance.json', 'deac973ddae3259d92e4165b205727c87c746fc5c0dfb405ff601ceda0b8cffa', None),
}
REGISTERED = ('d9c0e6134bb0e8697a68a46665d2bbdfb2ecdf8c890f8af65d54be3eefb1a7d9', '97030c06a56538efb3243d86b6c2ac3dec37e13f9a19fc6e180163311e8f893f')
ROUTE = 'replay'

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(ROOT / "feasibility_checker"), str(ROOT / "solver_code")]
    from check_input import main
    raise SystemExit(main(ROOT, PID, CASES, REGISTERED, ROUTE))

