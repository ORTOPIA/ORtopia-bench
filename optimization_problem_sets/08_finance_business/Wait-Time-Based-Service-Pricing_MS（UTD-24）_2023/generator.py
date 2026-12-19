import random


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


def generate(seed, scale="large"):
    r=random.Random(seed)
    a=r.uniform(3.3,5.8)
    C=r.uniform(1.8,3.1)
    return dict(id=f'{scale}_{slot(seed,scale)+1:02}',service_cap_minutes=C,utility_linear=a,utility_quadratic=.5,waiting_cost=r.uniform(.1,.5),price_domain=[0,a],initial_workload=0,arrival_rate=r.uniform(.55,1.4),diagnostic_arrivals={'small':512,'medium':16384,'large':1000001}[scale],model='Poisson arrivals. U(t)=utility_linear*t-utility_quadratic*t^2. Waiting cost linear. Continuous time and service durations. Infinite-run revenue.'),{}


def service(d,wait,price):
    t=min(d['service_cap_minutes'],max(0.,(d['utility_linear']-price)/(2*d['utility_quadratic'])))
    return t if (d['utility_linear']-price)*t-d['utility_quadratic']*t*t>=wait*d['waiting_cost'] else 0.


PROBLEM = "P0509"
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
