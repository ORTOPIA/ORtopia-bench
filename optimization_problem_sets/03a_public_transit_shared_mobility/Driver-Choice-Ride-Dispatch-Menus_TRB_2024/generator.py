"""Input-only generator. Seeded independently of the solver and output files."""
import random


def generate(seed, scale="large"):
    r = random.Random(seed)
    n, cap = {"small": (4, 2), "medium": (9, 3), "large": (708, 5)}[scale]
    D = [f"D{i}" for i in range(n)]
    O = [f"O{i}" for i in range(2*n)]
    zones = max(3, int(n**.5))
    market = [(r.randrange(zones), r.randint(5, 35)) for _ in O]
    u = {}
    for driver in D:
        home = r.randrange(zones)
        u[driver] = {o: price + r.randrange(16) + 8*(home==zone)
                     for o,(zone,price) in zip(O,market)}
    # Correlated surge creates conflicting strict top choices without assigning menus.
    hot = r.choice(O)
    for driver in r.sample(D, cap+1):
        u[driver][hot] = r.randint(59, 80)
    return dict(D=D, O=O, a=cap, b=2, u_do=u,
                u_decline={k:r.randint(15,70) for k in D},
                dispatch_market="multi_exposure_v2"), {}


PROBLEM = "P0111"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
