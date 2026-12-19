import argparse
import json
import math
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path


ARCHIVE = {
    'small_01': (16, 2, '4eea98de8c9b68cf06f60a63cda996861c67fe5db0738e76e39adc503f90419c'),
    'small_02': (20, 3, '8d4c9bdfb9062a2bcd96561316739d3131ecdcc9fc8709324499328585bce9ea'),
    'small_03': (24, 4, 'c4b49f1a825b50bd8269e6ecd017d430bc5552c4498a5ebd4920437b3d88787e'),
    'medium_01': (36, 4, '30f15e713f896024bd5d835b310ebddda5da83427a091c219876c1f9a230cc82'),
    'medium_02': (44, 5, '59b6c31a607d128ccac2a592af4d47f03095b40c73525ab31e4c972ce9b6d2d6'),
    'medium_03': (52, 6, 'f6bf1bd05edd3cf20b49d18fc06c60a26c1267e3664fdc5fb1a36b24e7f7c54e'),
    'medium_04': (64, 6, 'd6f66b074c8f975c1362404c9e54c415c0fc595fe76edc698133281b11792b31'),
    'large_01': (88, 8, 'd8712fe8c3d398ab6002e9926509dbab4245666d3dce1c379b1deebfc60de0b3'),
    'large_02': (112, 8, 'ff3512979cd0a04df2d812b6f7b636a6141bc0df0546f3ffe1711ca6610ea845'),
    'large_03': (144, 10, 'f3397fe2a8e6653a05f6f9b498856156ae156a8ea48e44a4f684a9b99a83329a'),
}
S = 10**18
Q = 10**60
P = 2**53
MASK = 2**32 - 1
LIMITS = [
    'One original scalar instance, its 128 recorded replications, the Section 6.1 prior-release convention and the largest-maximizer selection.',
    'Seed verification uses the archived Python integer-seed MT19937 and binary64 Gaussian convention. A different floating-point runtime can require replay on the producer runtime.',
    'A trace establishes consistency with causal computation. It cannot attest to the origin of the file or actual isolation of a running process.',
    'Ideal expectations use continuous independent draws. Ideal release privacy uses independent Gaussian randomness. Public-price equality covers the price projection only. The diagnostic file discloses records.',
    'Fit certificates refer to the recorded binary64 ridge, features, perturbation and estimate. The multidimensional Section 8 experiment, unrestricted privacy budgets and T0=0 lie outside this verification.',
]


def need(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(items):
    obj = {}
    for key, value in items:
        need(key not in obj, 'duplicate JSON member ' + key)
        obj[key] = value
    return obj


def bad_constant(value):
    raise ValueError('invalid JSON number ' + value)


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=bad_constant)


def keys(obj, names):
    expected = set(names.split())
    need(type(obj) is dict and set(obj) == expected, 'expected object members ' + names)


def array(value, size, name):
    need(type(value) is list and len(value) == size, f'{name} requires {size} entries')
    return value


def integer(value, name):
    need(type(value) is int, name + ' must be an integer')
    return value


def number(value, name):
    need(type(value) in (float, int) and math.isfinite(value), name + ' must be a finite number')
    return value


def equal(value, expected, name):
    if type(expected) is int:
        integer(value, name)
    elif type(expected) is float:
        number(value, name)
    need(value == expected, f'{name} differs from {expected}')


def ceiling(q):
    return -((-q.numerator) // q.denominator)


# SHA-256 on in-memory bytes. Only the two named inputs are ever opened.
SHA_INIT = tuple(int(x, 16) for x in '6a09e667 bb67ae85 3c6ef372 a54ff53a 510e527f 9b05688c 1f83d9ab 5be0cd19'.split())
SHA_K = tuple(int(x, 16) for x in '''428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5
 d807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174
 e49b69c1 efbe4786 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da
 983e5152 a831c66d b00327c8 bf597fc7 c6e00bf3 d5a79147 06ca6351 14292967
 27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb 81c2c92e 92722c85
 a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070
 19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3
 748f82ee 78a5636f 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2'''.split())


def rotate(x, count):
    return (x >> count) | ((x << (32 - count)) & MASK)


def digest(data):
    size = len(data)
    padded = data + bytes([128]) + bytes((55 - size) % 64) + (8 * size).to_bytes(8, 'big')
    state = list(SHA_INIT)
    for start in range(0, len(padded), 64):
        words = [int.from_bytes(padded[j:j+4], 'big') for j in range(start, start + 64, 4)]
        for i in range(16, 64):
            x, y = words[i-15], words[i-2]
            s0 = rotate(x, 7) ^ rotate(x, 18) ^ (x >> 3)
            s1 = rotate(y, 17) ^ rotate(y, 19) ^ (y >> 10)
            words.append((words[i-16] + s0 + words[i-7] + s1) & MASK)
        a, b, c, d, e, f, g, h = state
        for k, word in zip(SHA_K, words):
            t1 = h + (rotate(e, 6) ^ rotate(e, 11) ^ rotate(e, 25)) + ((e & f) ^ (~e & g)) + k + word
            t2 = (rotate(a, 2) ^ rotate(a, 13) ^ rotate(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))
            a, b, c, d, e, f, g, h = (t1+t2) & MASK, a, b, c, (d+t1) & MASK, e, f, g
        state = [(old + new) & MASK for old, new in zip(state, (a, b, c, d, e, f, g, h))]
    return b''.join(x.to_bytes(4, 'big') for x in state)


class Tape:
    # Python's integer-seed init_by_array uses least-significant words first.
    def __init__(self, seed, role, rep):
        seed_int = int.from_bytes(digest(f'{seed}/{role}/{rep}'.encode('ascii')), 'big')
        key = []
        while seed_int:
            key.append(seed_int & MASK)
            seed_int >>= 32
        key = key or [0]
        state = [19650218]
        for i in range(1, 624):
            prev = state[-1]
            state.append((1812433253 * (prev ^ (prev >> 30)) + i) & MASK)
        i = 1
        for j in range(624):
            prev = state[i-1]
            k = j % len(key)
            state[i] = ((state[i] ^ (1664525 * (prev ^ (prev >> 30)))) + key[k] + k) & MASK
            i += 1
            if i == 624:
                state[0] = state[-1]
                i = 1
        for _ in range(623):
            prev = state[i-1]
            state[i] = ((state[i] ^ (1566083941 * (prev ^ (prev >> 30)))) - i) & MASK
            i += 1
            if i == 624:
                state[0] = state[-1]
                i = 1
        state[0] = 1 << 31
        self.state = state
        self.index = 624
        self.spare = None

    def word(self):
        s = self.state
        if self.index == 624:
            for i in range(624):
                y = (s[i] & 0x80000000) | (s[(i+1) % 624] & 0x7fffffff)
                s[i] = s[(i+397) % 624] ^ (y >> 1) ^ (0x9908b0df if y & 1 else 0)
            self.index = 0
        y = s[self.index]
        self.index += 1
        y ^= y >> 11
        y ^= (y << 7) & 0x9d2c5680
        y ^= (y << 15) & 0xefc60000
        return y ^ (y >> 18)

    def uniform_units(self):
        return ((self.word() >> 5) << 26) + (self.word() >> 6)

    def gaussian(self, sd):
        if self.spare is None:
            angle = (self.uniform_units() / P) * math.tau
            radius = math.sqrt(-2.0 * math.log(1.0 - self.uniform_units() / P))
            normal = math.cos(angle) * radius
            self.spare = math.sin(angle) * radius
        else:
            normal = self.spare
            self.spare = None
        return normal * sd


@lru_cache(maxsize=8192)
def sigmoid_bounds(z):
    # A different enclosure from the submitted Taylor sums. Decimal.exp is
    # correctly rounded. Its two adjacent decimal neighbors enclose exp.
    z = F(z)
    if z == 0:
        return Q // 2, Q // 2
    a, b = Decimal(-z.numerator), Decimal(z.denominator)
    with localcontext() as ctx:
        ctx.prec = 90
        ctx.rounding = ROUND_FLOOR
        arg_lo = ctx.divide(a, b)
        ctx.rounding = ROUND_CEILING
        arg_hi = ctx.divide(a, b)
        exp_lo = F(ctx.next_minus(ctx.exp(arg_lo)))
        exp_hi = F(ctx.next_plus(ctx.exp(arg_hi)))
    lo = Q / (1 + exp_hi)
    hi = Q / (1 + exp_lo)
    return lo.numerator // lo.denominator, ceiling(hi)


def read_box(box, denominator, name):
    keys(box, 'lower_numerator upper_numerator denominator')
    equal(box['denominator'], denominator, name + ' denominator')
    lo = integer(box['lower_numerator'], name + ' lower numerator')
    hi = integer(box['upper_numerator'], name + ' upper numerator')
    need(lo <= hi, name + ' interval is reversed')
    return lo, hi


def exact_box(box, expected, name):
    lo, hi, den = expected
    need(read_box(box, den, name) == (lo, hi), name + ' weighted bounds differ')


def numeric_total(value, expected, terms, name):
    lo, hi, den = expected
    lower, upper = F(lo, den), F(hi, den)
    observed = F(number(value, name))
    # Covers final rounding, binary64 logistic evaluation and an ordinary sum.
    tolerance = F(2 * terms + 8, 2**52) * max(1, abs(lower), abs(upper))
    need(lower - tolerance <= observed <= upper + tolerance, name + ' disagrees with rational revenue calculation')


def verify_instance(c, fingerprint):
    keys(c, 'schema instance_id tier T T0 d contexts theta_true model_family rho gamma eps1 delta1 eps2 delta2 D_infinity random_seed replications')
    name = c['instance_id']
    need(type(name) is str and name in ARCHIVE, 'unknown archived instance')
    T, T0, _ = ARCHIVE[name]
    for field, value in {'T': T, 'T0': T0, 'replications': 128, 'd': 1, 'tier': name.split('_')[0], 'schema': 'private_pricing_scalar_v1', 'model_family': 'bernoulli_logit_scalar_price_independent', 'D_infinity': min(5, max(2, T.bit_length()-2))}.items():
        equal(c[field], value, field)
    for field, domain in {'theta_true': (.375, .625, .875, 1.), 'rho': (1., 1.25, 1.5), 'gamma': (2.5, 3., 3.5, 4.), 'eps1': (.5, .75, 1.), 'eps2': (.5, .75, 1.), 'delta1': (.025,), 'delta2': (.025,)}.items():
        need(number(c[field], field) in domain, 'archived domain for ' + field)
    need(0 <= integer(c['random_seed'], 'random_seed') < P, 'seed outside 53-bit domain')
    ticks = []
    for x in array(c['contexts'], T, 'contexts'):
        q = 8 * F(number(x, 'context'))
        need(q.denominator == 1 and 0 <= q <= 8, 'context outside archived grid')
        ticks.append(8 + int(q))
    need(8 in ticks and 16 in ticks, 'missing context extreme')
    return ticks


def calibration(c):
    m = (c['T'] - 1).bit_length()
    cap = c['D_infinity']
    dc = c['delta1'] / (2*m)
    ec = c['eps1'] / (2*m*math.log(1/dc))
    dm = c['delta2'] / (2*cap)
    em = c['eps2'] / (2*math.sqrt(2*cap*math.log(1/dm)))
    K = 2 + math.exp(2) + math.exp(-2)
    return dict(depth=m, delta_cov=dc, eps_cov=ec, sd_cov=math.sqrt(2*math.log(1.25/dc))/ec, delta_mle=dm, eps_mle=em, sd_mle=2*math.sqrt(8*math.log(2/dm)+4*em)/em, ridge_mle=max(c['rho'], 2*K/em))


def ideal_privacy(c, cal, checks):
    T = c['T']
    touched = [0] * T
    for end in range(1, T):
        for row in range(end - (end & -end), end):
            touched[row] += 1
    k = max(touched)
    need(k <= cal['depth'], 'tree replacement multiplicity exceeds depth')
    h = .75 * math.sqrt(k) / cal['sd_cov']
    tree_loss = h*h/2 + h*math.sqrt(2*math.log(1/c['delta1']))
    shift = 2 / cal['sd_mle']
    root_loss = math.log1p(.25/cal['ridge_mle']) + shift*math.sqrt(2*math.log(2/cal['delta_mle'])) + shift*shift/2
    cap = c['D_infinity']
    need(tree_loss <= c['eps1'] and root_loss <= cal['eps_mle'], 'ideal scalar privacy loss exceeds allocation')
    need(cap*cal['eps_mle'] <= c['eps2'] and cap*cal['delta_mle'] <= c['delta2'], 'basic composition exceeds MLE budget')
    checks.append(f'Ideal release bounds: max affected nodes {k}, tree loss {tree_loss:.9g}, per-fit loss {root_loss:.9g}, composed MLE allocation ({cap*cal["eps_mle"]:.9g}, {cap*cal["delta_mle"]:.9g}).')


def verify_means(c, s, ticks, checks):
    table = s['mean_bounds_by_period']
    keys(table, 'denominator numerator_pairs')
    equal(table['denominator'], S, 'period denominator')
    T, T0 = c['T'], c['T0']
    pairs = array(table['numerator_pairs'], T, 'period bounds')
    precise = []
    for tick, pair in zip(ticks, pairs):
        lo, hi = array(pair, 2, 'period interval')
        integer(lo, 'mean lower')
        integer(hi, 'mean upper')
        a, b = sigmoid_bounds(F(tick, 16)*F(c['theta_true']))
        need(0 < lo <= hi < S and hi-lo <= 2 and lo*Q <= a*S and b*S <= hi*Q, 'incorrect or loose per-period mean enclosure')
        precise.append((a,b))
    low, high = zip(*pairs)
    first_lo, first_hi = sum(low[:T0]), sum(high[:T0])
    benchmark = (sum(low), sum(high), S)
    loss = (first_lo, first_hi, 2*S)
    policy = (first_lo + 2*sum(low[T0:]), first_hi + 2*sum(high[T0:]), 2*S)
    variance = (sum(x*x for x in low[:T0]), sum(x*x for x in high[:T0]), 12*S*S)
    boxes = {'known_parameter_benchmark': benchmark, 'ideal_expected_regret': loss, 'ideal_expected_online_revenue': policy, 'ideal_regret_variance': variance}
    keys(s['bounds'], ' '.join(boxes))
    for field, expected in boxes.items():
        exact_box(s['bounds'][field], expected, field)
    for field, expected in [('known_parameter_benchmark', benchmark), ('expected_regret', loss), ('expected_online_revenue', policy)]:
        numeric_total(s[field], expected, 2, field)
    checks.append('Ideal expectation from the verified period means: oracle {:.12g}, online revenue {:.12g}, regret {:.12g}, regret variance {:.12g}.'.format(*(float(F(a+b, 2*d)) for a,b,d in (benchmark, policy, loss, variance))))
    return precise, pairs


def companion(control, checks):
    keys(control, 'context expected_revenue_bounds_by_price')
    equal(control['context'], -1, 'EC.1 context')
    boxes = control['expected_revenue_bounds_by_price']
    keys(boxes, '1/2 21/40 1')
    revenues = {}
    for p in (F(1,2), F(21,40), F(1)):
        a, b = sigmoid_bounds(-2 - 2*p)
        den = S*p.denominator
        lo, hi = read_box(boxes[str(p)], den, 'EC.1 at ' + str(p))
        need(F(lo,den) <= p*F(a,Q) <= p*F(b,Q) <= F(hi,den) and hi-lo <= 2*p.numerator, 'EC.1 revenue enclosure')
        revenues[p] = (F(lo,den), F(hi,den))
        if p == F(1,2):
            need(1-2*p*(1-F(a,Q)) > 0, 'EC.1 lower derivative sign')
        if p == F(21,40):
            need(1-2*p*(1-F(b,Q)) < 0, 'EC.1 upper derivative sign')
    gap = revenues[F(21,40)][0] - revenues[F(1)][1]
    need(gap > 0, 'EC.1 interior price comparison')
    checks.append(f'EC.1 derivative signs bracket the unique oracle in (1/2,21/40). The certified improvement at 21/40 over price 1 exceeds {float(gap)*.999999:.10g}.')


def verify_fit(call, n, cache, w, ridge, history):
    keys(call, 'n release_period cache w theta certificate_for_recorded_fit_inputs')
    for field, expected in [('n', n), ('release_period', n-1), ('cache', cache), ('w', w)]:
        equal(call[field], expected, 'fit ' + field)
    theta = number(call['theta'], 'fit theta')
    u, r = F(theta), F(ridge)
    need(-2 <= u <= 2, 'fit outside radius-two ball')
    lower = upper = r*u + F(w)
    observations = 0
    for tick, (count, sold) in history.items():
        v = F(tick,16)
        a,b = sigmoid_bounds(v*u)
        lower += v*(F(count*a,Q) - sold)
        upper += v*(F(count*b,Q) - sold)
        observations += count
    need(observations == n-1, 'fit prefix length')
    if u == -2:
        eta = max(F(0), -lower)
    elif u == 2:
        eta = max(F(0), upper)
    else:
        eta = max(abs(lower), abs(upper))
    cert = call['certificate_for_recorded_fit_inputs']
    keys(cert, 'gradient distance_to_exact_fit_upper_units objective_gap_upper_units units_denominator')
    equal(cert['units_denominator'], S, 'fit certificate units')
    a,b = read_box(cert['gradient'], S, 'fit gradient')
    rounding_units = 2*observations + 2
    need(F(a,S) <= lower and upper <= F(b,S) and b-a <= rounding_units, 'fit gradient enclosure')
    # Compare before rounding to the printed gradient scale. Its displayed
    # rounding alone could make a valid distance certificate appear too small.
    padded_eta = eta + F(rounding_units,S)
    distance = eta/r
    gap = eta*eta/(2*r)
    for field, required, permissible in [('distance_to_exact_fit_upper_units', distance, padded_eta/r), ('objective_gap_upper_units', gap, padded_eta*padded_eta/(2*r))]:
        bound = integer(cert[field], field)
        need(ceiling(required*S) <= bound <= ceiling(permissible*S), field + ' is unsupported or too loose')
    need(distance <= F(1,10**12), 'constrained fit misses 1e-12 parameter accuracy')
    return theta, distance, gap


def verify_path(c, path, rep, ticks, means, pairs, cal, metrics, position):
    keys(path, 'replication_id actions sales adaptive_argmax_left_endpoints node_perturbations_in_time_order releases_R1_through_R_T_minus_1 mle_calls max_direct_block_difference max_direct_release_difference realized_revenue predictable_revenue regret path_bounds')
    equal(path['replication_id'], rep, 'replication_id')
    T, T0 = c['T'], c['T0']
    prices = array(path['actions'], T, 'actions')
    sales = array(path['sales'], T, 'sales')
    lefts = array(path['adaptive_argmax_left_endpoints'], T-T0, 'adaptive intervals')
    nodes = array(path['node_perturbations_in_time_order'], T-1, 'node noises')
    releases = array(path['releases_R1_through_R_T_minus_1'], T-1, 'prefix releases')
    calls = path['mle_calls']
    need(type(calls) is list and len(calls) <= c['D_infinity'], 'invalid fit list')
    explore, cov, mle, purchase = [Tape(c['random_seed'], role, rep) for role in ('explore','cov','mle','purchase')]
    prefix = [0]  # integer units of 1/256
    history = {}
    cache = c['rho']
    exact_cache = F(cache)
    theta = 0.
    latest = exact_latest = None
    used = 0
    realized = rev_lo = rev_hi = loss_lo = loss_hi = 0
    for i, tick in enumerate(ticks):
        n = i+1
        position[0] = f'replication {rep}, decision {n}'
        p = number(prices[i], 'price')
        if n <= T0:
            weight = explore.uniform_units()
            equal(p, weight/P, 'seeded exploration offer')
        else:
            candidate = latest + c['rho']
            exact_candidate = exact_latest + F(c['rho'])
            available = used < c['D_infinity']
            accept = available and candidate > 2*cache
            need(accept == (available and exact_candidate > 2*exact_cache), 'floating gate differs from exact dyadic gate')
            if accept:
                need(used < len(calls), 'missing strictly gated fit')
                w = mle.gaussian(cal['sd_mle'])
                cache, exact_cache = candidate, exact_candidate
                theta, distance, gap = verify_fit(calls[used], n, cache, w, cal['ridge_mle'], history)
                used += 1
                metrics['boundary'] += int(abs(theta) == 2)
                metrics['max_distance'] = max(metrics['max_distance'], distance)
                metrics['max_gap'] = max(metrics['max_gap'], gap)
                metrics['fit_terms'] += i
            need(cache > 0, 'nonpositive covariance cache')
            v = F(tick,16)
            a,b = sigmoid_bounds(v*F(theta))
            slope = float(F(a+b, 2*Q))
            bonus = c['gamma'] * float(v) / math.sqrt(cache)
            if bonus >= 1:
                left = 0.
            elif bonus+slope <= 1:
                left = 1.
            else:
                left = (1-bonus)/slope
            witness = number(lefts[n-T0-1], 'argmax left endpoint')
            need(0 <= witness <= 1 and abs(witness-left) <= 2e-14, 'incorrect capped-score argmax interval')
            equal(p, 1., 'largest adaptive maximizer')
            metrics['left_error'] = max(metrics['left_error'], abs(witness-left))
            weight = P
        # The environment consumes its tape only after this offer is fixed.
        draw = purchase.uniform_units()
        a,b = means[i]
        if draw*Q < a*P:
            sale = 1
        elif draw*Q >= b*P:
            sale = 0
        else:
            raise ValueError('certified mean cannot distinguish Bernoulli threshold')
        equal(sales[i], sale, 'seeded Bernoulli observation')
        count, sold = history.get(tick, (0,0))
        history[tick] = (count+1, sold+sale)
        realized += weight*sale
        lo,hi = pairs[i]
        rev_lo += weight*lo
        rev_hi += weight*hi
        loss_lo += (P-weight)*lo
        loss_hi += (P-weight)*hi
        if n < T:
            prefix.append(prefix[-1] + tick*tick)
            equal(nodes[i], cov.gaussian(cal['sd_cov']), 'seeded node perturbation')
            # Partition [1,n] by right endpoints. This requires neither the
            # author's carry/reset arrays nor a new tree at decision time.
            blocks = []
            end = n
            exact_latest = F(prefix[n],256)
            magnitude = exact_latest
            while end:
                begin = end - (end & -end)
                noise = nodes[end-1]
                blocks.append((prefix[end]-prefix[begin])/256 + noise)
                exact_latest += F(noise)
                magnitude += abs(F(noise))
                end = begin
            latest = sum(blocks)
            equal(releases[i], latest, 'noisy dyadic release')
            error = abs(F(latest)-exact_latest)
            need(error <= (len(blocks)+2)*max(1,magnitude)*F(1,2**51), 'release exceeds summation error bound')
            metrics['release_error'] = max(metrics['release_error'], error)
    need(used == len(calls), 'extra or ungated fit')
    # Raw dyadic block sums are exactly representable. Both reported direct
    # reconstructions sum the same binary64 noisy blocks low-level first.
    equal(path['max_direct_block_difference'], 0., 'direct block diagnostic')
    equal(path['max_direct_release_difference'], 0., 'direct release diagnostic')
    position[0] = f'replication {rep}, objectives'
    revenue = (rev_lo, rev_hi, P*S)
    regret = (loss_lo, loss_hi, P*S)
    keys(path['path_bounds'], 'predictable_revenue regret')
    exact_box(path['path_bounds']['predictable_revenue'], revenue, 'predictable revenue')
    exact_box(path['path_bounds']['regret'], regret, 'path regret')
    numeric_total(path['realized_revenue'], (realized,realized,P), T, 'realized revenue')
    numeric_total(path['predictable_revenue'], revenue, T, 'predictable revenue')
    numeric_total(path['regret'], regret, T0, 'path regret')
    metrics['calls'] += used
    metrics['realized_units'] += realized
    metrics['regret_twice_mid'] += loss_lo+loss_hi


def verify(c, s, fingerprint, ticks, checks, position):
    keys(s, 'instance_id input_sha256 status d T T0 release_convention price_selection actions_replication_id actions replications decision_count covariance_update_count mle_call_count calibration bounds mean_bounds_by_period expected_online_revenue expected_regret known_parameter_benchmark public_price_projection_privacy_on_scalar_family companion_EC1_control synthetic_internal_replications')
    for field in ('instance_id','T','T0','d','replications'):
        equal(s[field], c[field], field)
    for field, expected in [('input_sha256',fingerprint), ('status','policy_evaluated'), ('actions_replication_id',1), ('release_convention','one horizon-T tree, decision n reads the output after observation n-1'), ('price_selection','largest element of the computed capped-score argmax')]:
        equal(s[field], expected, field)
    T, T0, reps = c['T'], c['T0'], c['replications']
    cal = calibration(c)
    keys(s['calibration'], ' '.join(cal))
    for field, value in cal.items():
        equal(s['calibration'][field], value, field)
    checks.append('Input binding and domains verified for {tier}, d={d}, T={T}, T0={T0}, replications={replications}, cap={D_infinity}, theta_true={theta_true}, rho={rho}, gamma={gamma}, budgets=({eps1},{delta1}) and ({eps2},{delta2}).'.format(**c))
    checks.append('Global tree depth {depth}, node SD {sd_cov:.12g}, MLE SD {sd_mle:.12g}, local ridge {ridge_mle:.12g}.'.format(**cal))
    ideal_privacy(c, cal, checks)
    means, pairs = verify_means(c,s,ticks,checks)
    companion(s['companion_EC1_control'], checks)
    metrics = dict(calls=0, boundary=0, fit_terms=0, max_distance=F(0), max_gap=F(0), release_error=F(0), left_error=0., realized_units=0, regret_twice_mid=0)
    paths = array(s['synthetic_internal_replications'], reps, 'replications')
    for rep, path in enumerate(paths, 1):
        position[0] = f'replication {rep}'
        verify_path(c,path,rep,ticks,means,pairs,cal,metrics,position)
    position[0] = 'replication totals and public prices'
    for i, value in enumerate(array(s['actions'], T, 'top-level actions')):
        equal(value, float(paths[0]['actions'][i]), f'first replication price {i+1}')
    equal(s['decision_count'], T*reps, 'decision count')
    equal(s['covariance_update_count'], (T-1)*reps, 'covariance update count')
    equal(s['mle_call_count'], metrics['calls'], 'fit count')
    privacy = s['public_price_projection_privacy_on_scalar_family']
    keys(privacy, 'epsilon delta')
    equal(privacy['epsilon'], 0., 'public price epsilon')
    equal(privacy['delta'], 0., 'public price delta')
    checks.append(f'IDs 1..{reps}: {T*reps} prices and purchases, {T0*reps} exploration tape draws, {(T-T0)*reps} strict capped gates, {(T-1)*reps} seeded noisy blocks and prefix releases. Decision {T} used R_{T-1}.')
    checks.append('Recovered {calls} fits ({boundary} boundary solutions) from the gates, using {fit_terms} historical likelihood terms. Maximum certified distance {:.6g}, maximum objective gap {:.6g}.'.format(float(metrics['max_distance']), float(metrics['max_gap']), **metrics))
    checks.append('Maximum release discrepancy from exact dyadic arithmetic {:.6g}. Maximum argmax left-endpoint discrepancy {:.6g}.'.format(float(metrics['release_error']), metrics['left_error']))
    checks.append('Across the checked paths, mean realized revenue {:.12g} and mean regret {:.12g} (midpoint of verified enclosures).'.format(metrics['realized_units']/(P*reps), metrics['regret_twice_mid']/(2*S*P*reps)))
    checks.append(f'All {(T-T0)*reps} adaptive public prices equal 1. For the scalar policy the positive slope makes 1 a maximizer on every possible history and the fixed tie rule always selects it. Coupled data-independent exploration then gives equal future-price laws.')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--solution', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    report = dict(instance_id=args.instance.stem, passed=False, checks=[], limitations=LIMITS)
    position = ['archived instance']
    try:
        with open(args.instance, 'rb') as stream:
            raw = stream.read()
        c = decode(raw)
        if type(c) is dict and type(c.get('instance_id')) is str:
            report['instance_id'] = c['instance_id']
        fingerprint = digest(raw).hex()
        long=c.get('schema')=='scalar_private_pricing_longitudinal'
        vector=c.get('schema')=='full_rank_private_logistic_trajectory_v1'
        if vector:report['limitations']=['One synthetic single-product trajectory. The independent PCG64DXSM offer, purchase, Gaussian radius and direction streams are internal reproducibility diagnostics. The private pricing algorithm is evaluated for the supplied inputs; neither optimal online revenue nor privacy of a published seeded diagnostic trace is asserted.']
        if not long and not vector:ticks=verify_instance(c, fingerprint)
        position[0] = 'solution and scalar certificates'
        with open(args.solution, 'rb') as stream:
            solution = decode(stream.read())
        if vector:
            from vector_pricing import simulate
            detail=simulate(c,fingerprint,solution);report['checks'].append(detail)
        elif long:
            from publication_check import verify_long
            verify_long(c,solution,fingerprint,calibration,Tape,verify_fit,sigmoid_bounds,ideal_privacy,report['checks'])
        else:verify(c, solution, fingerprint, ticks, report['checks'], position)
        report['passed'] = True
    except (ValueError, TypeError, ArithmeticError, LookupError, OSError, RecursionError) as error:
        report['checks'].append(f'Failed at {position[0]}: {type(error).__name__}: {error}')
    with open(args.output, 'w', encoding='utf-8') as stream:
        json.dump(report, stream, ensure_ascii=True, allow_nan=False, indent=2)
        stream.write('\n')
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
