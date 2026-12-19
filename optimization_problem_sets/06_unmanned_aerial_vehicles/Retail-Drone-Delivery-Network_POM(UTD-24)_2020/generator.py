import random


def generate(seed, scale="large"):
    r = random.Random(int(seed))
    m = {"small":8,"medium":40,"large":200}[scale]
    return {"M":m,"lambda":r.uniform(.8,2.8),"m":r.uniform(1.5,4.5),
            "alpha":r.uniform(.18,3.5),"k":r.uniform(.075,1.65)}, {}


PROBLEM = "P0039"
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
