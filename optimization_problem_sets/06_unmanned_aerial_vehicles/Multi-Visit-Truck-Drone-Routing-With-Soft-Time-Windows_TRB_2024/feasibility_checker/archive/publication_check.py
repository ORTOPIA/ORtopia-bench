import json
import math
from pathlib import Path


def read(path):
    return json.loads(Path(path).read_bytes())

def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(instance_path, solution_path):
    inp, out = read(instance_path), read(solution_path)
    require(out['instance_id']==inp['metadata']['instance_id'], 'Wrong instance')
    import independent_rows as checker
    x=checker.unpack(inp,checker,out['variables'])
    model=checker.formulate(checker.preprocess(inp))
    require(set(x)==set(model.columns), 'Assignment column set differs')
    checks=checker.evaluate(model,x)
    require(checks['violated_count']==0 and math.isclose(checks['objective'],out['objective_value'],rel_tol=1e-9,abs_tol=1e-7),
            'Original model rows or objective violated')
    return dict(passed=True,scope='independent primal rows and objective',optimality_checked=False,objective=checks['objective'])
