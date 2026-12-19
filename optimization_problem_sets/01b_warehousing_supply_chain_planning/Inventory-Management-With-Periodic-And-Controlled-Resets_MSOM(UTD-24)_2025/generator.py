import random
from fractions import Fraction as F


def slot(seed,scale):
    return seed%(4 if scale=='medium' else 3)


# Entries give the deadline, capacity in lots, atom count and discount.
DESIGNS = {
    'small': [(2, 4, 3, '1/2'), (1, 5, 3, '2/3'), (3, 8, 3, '3/4')],
    'medium': [(4, 12, 4, '4/5'), (5, 16, 4, '5/6'),
               (6, 18, 5, '7/8'), (7, 20, 5, '9/10')],
    'large': [(5, 167000, 6, '9/10'), (6, 143000, 7, '12/13'),
              (7, 125000, 8, '19/20')],
}


def make_case(name, design, rng, seed):
    k, lots, count, gamma = design
    if name == 'small_01' and lots == 1:
        capacity = F(1)
        demands = [F(0), F(2)]
        weights = [1, 1]
        cu, cr, penalty = F(1), F(1, 2), F(6)
        health = [F(1), F(2)]
        initial_x, initial_t = F(3, 4), 1
    else:
        lot = rng.choice([F(1, 2), F(1), F(5, 4), F(3, 2)])
        capacity = lots * lot
        inside = sorted(rng.sample(range(1, lots), count - 2))
        high = lots + rng.randint(1, max(1, lots // 3))
        demands = [lot * d for d in [0] + inside + [high]]
        weights = [rng.randint(1, 8) for _ in demands]
        cu = F(rng.randint(3, 9), 4)
        cr = F(rng.randint(1, 6), 4)
        penalty = F(rng.randint(14, 32), 2)
        health = [F(rng.randint(1, 4), 4)]
        for _ in range(1, k):
            health.append(health[-1] + F(rng.randint(1, 5), 4))
        initial_x = lot * F(2 * rng.randrange(lots) + 1, 2)
        initial_t = rng.randrange(k)
        if name == 'medium_03':
            initial_t = k-1
        if name == 'medium_04':
            initial_x = capacity - lot / 2
    if name.startswith('large_') and lots >= 100000:
        # Include a one-lot atom so that the physical demand law induces the intended mesh.
        demands[1] = lot
    total = sum(weights)
    return {
        'paper': 29, 'instance_id': name, 'generator_seed': seed,
        'k': k, 'capacity': str(capacity), 'gamma': gamma,
        'c_u': str(cu), 'c_r': str(cr), 'p': str(penalty),
        'q': [str(q) for q in health], 'x0': str(initial_x), 't0': initial_t,
        'demand': [{'d': str(d), 'prob': str(F(w, total))}
                   for d, w in zip(demands, weights)],
    }


def generate(seed, scale="large"):
    j=slot(seed,scale)
    d=make_case(f'{scale}_{j+1:02d}',DESIGNS[scale][j],random.Random(seed),seed)
    return d,{}


PROBLEM = "P0489"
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
