"""Spatial tasks. Discretization used in integration does not constrain the admitted designs."""

from common import source


def solve528(d, i):
    m = source(528, "solver_code/continuous528.py")
    result = m.solve(d)
    check = source(528, "solver_code/certify528.py").check_continuous(d, result)
    if not check["passed"]:
        raise ValueError(check["reason"])
    return dict(
        kind="continuous_global_interval",
        score=[result["lower_bound"], result["upper_bound"]],
        policy=result["optimizer"],
        certificate=result,
    )
