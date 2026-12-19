"""Independently check a submitted solution against a public instance."""
from pathlib import Path
from check_solution import check as certify


def check(instance_path,solution_path):
    try:
        if not __debug__:
            raise RuntimeError("Use the checker with assertions enabled")
        instance,solution=Path(instance_path),Path(solution_path)
        return certify(instance.read_bytes(),solution.read_bytes(),3600)
    except Exception as exc:
        return dict(passed=False,error=f"{type(exc).__name__}: {exc}")
