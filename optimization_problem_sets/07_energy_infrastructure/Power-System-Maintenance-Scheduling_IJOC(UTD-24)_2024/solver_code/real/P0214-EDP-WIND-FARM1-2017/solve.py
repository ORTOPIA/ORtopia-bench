"""Solve over disjoint equivalence classes with exact integer costs and exact reliability."""
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

root = Path(__file__).resolve().parent
data = json.loads((root/"instance.json").read_text())
w, n = data["window_count"], data["periods"]
groups = []
for fail in data["unit_day_failure_numerators"]:
    eq = {}
    for t, k in enumerate(fail, 1):
        cost_num = 3*k if t == n+1 else w + 2*k
        eq.setdefault((w-k,cost_num), []).append(t)
    groups.append(list(eq.items()))
best = None
solutions = 0
feasible = 0
class_feasible = 0
total_classes = math.prod(map(len,groups))
for state in itertools.product(*groups):
    if 4*math.prod(key[0] for key, days in state) < 3*w**len(groups):
        continue
    class_feasible += 1
    multiplicity = math.prod(len(days) for key,days in state)
    feasible += multiplicity
    value = sum(key[1] for key,days in state)
    schedule = tuple(days[0] for key,days in state)
    if best is None or value < best:
        best, witness, solutions = value, schedule, multiplicity
    elif value == best:
        witness = min(witness, schedule)
        solutions += multiplicity
if best is None:
    raise ValueError("Infeasible empirical master")
f = data["unit_day_failure_numerators"]
p = Fraction(math.prod(w-f[i][t-1] for i,t in enumerate(witness)),w**len(groups))
number_of_covers=(n+1)**len(groups)-feasible
out=dict(status="globally_optimal_for_specified_master", assignment=dict(zip(data["units"],witness)),
    theta_all_scenarios=0, expected_cost=str(Fraction(best,w)), global_lower_bound=str(Fraction(best,w)),
    probability_zero_recorded_failures=str(p), optimal_schedules=solutions, feasible_schedules=feasible,
    enumerated_classes=total_classes, feasible_classes=class_feasible, unit_equivalence_classes=list(map(len,groups)),
    total_schedules=(n+1)**len(groups), forbidden_schedules=number_of_covers, size=dict(
        assignment_binary=len(groups)*(n+1), recourse_continuous=len(data["scenarios"]),
        assignment_rows=len(groups), reliability_rows=number_of_covers, lower_bound_rows=len(data["scenarios"]),
        total_variables=len(groups)*(n+1)+len(data["scenarios"]),
        total_explicit_rows=len(groups)+number_of_covers+len(data["scenarios"])))
(root/"solution.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out))
