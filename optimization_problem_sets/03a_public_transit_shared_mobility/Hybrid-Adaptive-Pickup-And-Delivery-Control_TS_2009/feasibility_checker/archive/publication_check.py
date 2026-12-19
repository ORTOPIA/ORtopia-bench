"""Independently check a submitted solution against a public instance."""
from pathlib import Path
from verify_solution import check_pair


def check(instance_path,solution_path):
    try:
        if not __debug__:
            raise RuntimeError("Use the checker with assertions enabled")
        instance,solution=Path(instance_path),Path(solution_path)
        return check_pair(instance,solution)
    except Exception as exc:
        return dict(passed=False,error=f"{type(exc).__name__}: {exc}")
