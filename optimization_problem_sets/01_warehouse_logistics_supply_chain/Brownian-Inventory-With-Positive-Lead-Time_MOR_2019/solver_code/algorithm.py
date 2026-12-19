import hashlib
import json
import math
from fractions import Fraction

import numpy as np


IDS = (
    'small_01', 'small_02', 'small_03',
    'medium_01', 'medium_02', 'medium_03', 'medium_04',
    'large_01', 'large_02', 'large_03',
)
TIERS = {'small': (4, 10, 100), 'medium': (6, 13, 10000),
         'large': (8, 19, 1000000)}
PRIMITIVES = ('lead_time', 'brownian_drift', 'brownian_variance_rate',
              'discount_rate', 'upward_unit_cost', 'downward_unit_cost')
UP = 2
DOWN = 8
RADIX = UP + 1
STRIDE = DOWN + 1
ALPHABET = b'0123456789ABCDEFGHIJKLMNOPQ'


def _layers(periods, lead):
    close = periods - lead
    layers = []
    for t in range(periods):
        queues = [0]
        for order_time in range(t - lead + 1, t):
            digits = range(RADIX) if 0 <= order_time < close else (0,)
            queues = [prefix * RADIX + digit for prefix in queues for digit in digits]
        low = -(DOWN + 1) * t
        high = t + UP * max(0, t - lead + 1)
        layers.append((low, high, queues))
    return layers


def make_instance(base, instance_id, seed, target):
    if instance_id not in IDS or base.get('instance_id', instance_id) != instance_id:
        raise ValueError('Expected the published input for the requested ID')
    size = instance_id.split('_', 1)[0]
    lead, minimum_periods, threshold = TIERS[size]
    if target != threshold:
        raise ValueError('Target must equal the tier threshold')
    material = json.dumps([instance_id, seed], sort_keys=True, ensure_ascii=True,
                          allow_nan=False, separators=(',', ':')).encode('ascii')
    periods = minimum_periods + (hashlib.sha256(material).digest()[0] & 1)

    source = base['parameters']
    parameters = {key: source[key] for key in PRIMITIVES}
    parameters['holding_cost'] = {key: source['holding_cost'][key]
                                  for key in ('negative_slope', 'positive_slope')}
    profile = source['initial_profile']
    receipts = [{'due_time': row['due_time'], 'amount': row['amount']}
                for row in profile['receipts']]
    receipts.sort(key=lambda row: row['due_time'])
    parameters['initial_profile'] = {'initial_content': profile['initial_content'],
                                     'receipts': receipts}

    physical_lead = Fraction(parameters['lead_time'])
    step = physical_lead / lead
    variance = Fraction(parameters['brownian_variance_rate']) * step
    gamma = Fraction(parameters['discount_rate'])
    if step <= 0 or variance <= 0 or gamma <= 0:
        raise ValueError('Expected positive lead, variance and discount rate')
    if any(Fraction(parameters[key]) < 0 for key in PRIMITIVES[-2:]) or any(
            Fraction(slope) < 0 for slope in parameters['holding_cost'].values()):
        raise ValueError('Expected nonnegative costs and slope magnitudes')
    if any(not (0 < Fraction(row['due_time']) <= physical_lead)
           or Fraction(row['amount']) < 0 for row in receipts):
        raise ValueError('Invalid pre-horizon receipt')

    twice_variance = 2 * variance
    exponent = (twice_variance.numerator.bit_length()
                - twice_variance.denominator.bit_length()) // 2
    quantum = Fraction(2) ** exponent
    while quantum * quantum < twice_variance:
        quantum *= 2
    while (quantum / 2) ** 2 >= twice_variance:
        quantum /= 2
    edge = variance / (2 * quantum * quantum)
    weights = [edge.numerator, edge.denominator - 2 * edge.numerator, edge.numerator]

    x = gamma * step
    polynomial = 1 + x + x*x/2 + x**3/6 + x**4/24
    grid = 65536
    discount = Fraction(max(1, min(grid - 1, round(grid / polynomial))), grid)
    review = {'periods': periods, 'lead_steps': lead,
              'stock_quantum': [quantum.numerator, quantum.denominator],
              'shock_weights': weights, 'up_limit': UP, 'down_limit': DOWN,
              'discount': [discount.numerator, discount.denominator]}

    variables = constraints = 0
    for t, (low, high, queues) in enumerate(_layers(periods, lead)):
        states = (high - low + 1) * len(queues)
        up_count = RADIX if t < periods - lead else 1
        constraints += states
        variables += states * up_count * STRIDE
    if min(variables, constraints) < threshold:
        raise ArithmeticError('Reachable model is below its tier threshold')
    return {'id': instance_id, 'variables': variables, 'constraints': constraints,
            'target': threshold, 'parameters': parameters, 'review': review}


def _stage_ticks(instance, layers):
    parameters = instance['parameters']
    review = instance['review']
    quantum = Fraction(*review['stock_quantum'])
    step = Fraction(parameters['lead_time']) / review['lead_steps']
    mean = Fraction(parameters['brownian_drift']) * step
    profile = parameters['initial_profile']
    initial = Fraction(profile['initial_content'])
    receipts = [(Fraction(row['due_time']), Fraction(row['amount']))
                for row in profile['receipts']]
    shortage, surplus = (Fraction(parameters['holding_cost'][key])
                         for key in ('negative_slope', 'positive_slope'))
    fees = [quantum * Fraction(parameters[key]) for key in PRIMITIVES[-2:]]
    denominator = math.lcm(*(fee.denominator for fee in fees))
    holding = []
    for t, (low, high, _) in enumerate(layers):
        left, right = t * step, (t + 1) * step
        start = left
        level = initial + t * mean
        pieces = []
        for date, amount in receipts:
            if date <= left:
                level += amount
            elif date < right:
                pieces.append((date - start, level))
                start = date
                level += amount
            else:
                break
        pieces.append((right - start, level))
        costs = []
        for stock in range(low - DOWN, high + 1):
            shift = quantum * stock
            cost = Fraction(0)
            for duration, baseline in pieces:
                content = baseline + shift
                cost += duration * (shortage * -content if content < 0 else surplus * content)
            costs.append(cost)
            denominator = math.lcm(denominator, cost.denominator)
        holding.append(costs)
    fee_ticks = [fee.numerator * (denominator // fee.denominator) for fee in fees]
    hold_ticks = [[cost.numerator * (denominator // cost.denominator) for cost in row]
                  for row in holding]
    return denominator, fee_ticks, hold_ticks


def _unpack(row, size):
    for offset in range(0, len(row), size):
        yield int.from_bytes(row[offset:offset + size], 'little')


def _backward(layers, review, fees, holding):
    periods = len(layers)
    lead = review['lead_steps']
    divisor = RADIX ** (lead - 2)
    weights = review['shock_weights']
    probability_den = sum(weights)
    discount_num, discount_den = review['discount']
    stage_bound = max(max(row) for row in holding) + UP * fees[0] + DOWN * fees[1]
    policy = [None] * periods
    future = None
    next_size = next_width = 0
    scale = 1
    for t in range(periods - 1, -1, -1):
        low, high, queues = layers[t]
        width = high - low + 1
        post_width = width + DOWN
        if future is not None:
            scale *= probability_den * discount_den
        # The stored continuation is the probability-weighted numerator before discounting.
        bound = (periods - t) * stage_bound * scale * probability_den
        row_size = max(1, (bound.bit_length() + 7) // 8)
        groups = {}
        for queue in queues:
            groups.setdefault(queue % divisor, []).append(queue)
        groups = list(groups.items())
        packed = {}
        actions = {}
        hold = np.array([cost * scale for cost in holding[t]], dtype=object)
        down_fees = [fees[1] * d * scale for d in range(STRIDE)]
        up_count = RADIX if t < periods - lead else 1
        for start in range(0, len(groups), 8):
            block = groups[start:start + 8]
            block_queues = [queue for _, members in block for queue in members]
            shape = (len(block_queues), post_width)
            best_up = np.zeros(shape, dtype=np.uint8)
            if future is None:
                post = np.zeros(shape, dtype=object)
            else:
                # Each successor row is used by exactly one suffix group.
                decoded = np.fromiter(
                    (value for tail, _ in block for up in range(up_count)
                     for value in _unpack(future.pop(tail * RADIX + up), next_size)),
                    dtype=object, count=len(block) * up_count * next_width,
                ).reshape(len(block), up_count, next_width)
                group_rows = np.repeat(np.arange(len(block)),
                                       [len(members) for _, members in block])[:, None]
                due = np.array(block_queues, dtype=np.intp) // divisor
                columns = due[:, None] + np.arange(post_width, dtype=np.intp)[None, :]
                post = decoded[group_rows, 0, columns] * discount_num
                for up in range(1, up_count):
                    candidate = decoded[group_rows, up, columns] * discount_num
                    candidate += fees[0] * up * scale
                    better = candidate < post
                    np.copyto(post, candidate, where=better)
                    best_up[better] = up
                del decoded
            post += hold[None, :]
            value = post[:, DOWN:].copy()
            action = best_up[:, DOWN:].copy()
            action *= STRIDE
            for d in range(1, STRIDE):
                window = slice(DOWN - d, DOWN - d + width)
                candidate = post[:, window] + down_fees[d]
                better = candidate < value
                np.copyto(value, candidate, where=better)
                action[better] = best_up[:, window][better] * STRIDE + d
            for row, queue in enumerate(block_queues):
                actions[queue] = action[row].tobytes()
            if t > 0:
                expectation = value[:, :-2] * weights[0]
                expectation += value[:, 1:-1] * weights[1]
                expectation += value[:, 2:] * weights[2]
                for row, queue in enumerate(block_queues):
                    packed[queue] = b''.join(int(v).to_bytes(row_size, 'little')
                                             for v in expectation[row])
                del expectation
            else:
                root = int(value[0, 0])
        if future:
            raise ArithmeticError('Unconsumed continuation rows')
        policy[t] = actions
        future, next_size, next_width = packed, row_size, width - 2
    return root, scale, policy


def _propagate(layers, review, fees, holding, denominator, policy):
    weights = review['shock_weights']
    probability_den = sum(weights)
    discount_num, discount_den = review['discount']
    divisor = RADIX ** (review['lead_steps'] - 2)
    mass = {0: 1}
    mass_den = discount_top = discount_bottom = 1
    value = Fraction(0)
    words = []
    for t, (low, high, _) in enumerate(layers):
        width = high - low + 1
        if sum(mass.values()) != mass_den:
            raise ArithmeticError('Probability flow is not normalized')
        has_next = t + 1 < len(layers)
        if has_next:
            next_low, next_high, _ = layers[t + 1]
            next_width = next_high - next_low + 1
        following = {}
        word = bytearray()
        stage = 0
        for key in sorted(mass):
            amount = mass.pop(key)
            queue, column = divmod(key, width)
            code = policy[t][queue][column]
            word.append(ALPHABET[code])
            up, down = divmod(code, STRIDE)
            cost = holding[t][column + DOWN - down] + fees[0] * up + fees[1] * down
            stage += amount * cost
            if has_next:
                next_queue = (queue % divisor) * RADIX + up
                middle = low + column - down + queue // divisor - next_low
                if not 1 <= middle < next_width - 1:
                    raise ArithmeticError('Transition outside the reachable layer')
                middle_key = next_queue * next_width + middle
                for shock, weight in zip((-1, 0, 1), weights):
                    successor = middle_key + shock
                    following[successor] = following.get(successor, 0) + amount * weight
        words.append(word.decode('ascii'))
        value += Fraction(discount_top * stage, denominator * discount_bottom * mass_den)
        mass = following
        mass_den *= probability_den
        discount_top *= discount_num
        discount_bottom *= discount_den
    return value, words


def advance(instance, history):
    if history != []:
        raise ValueError('Expected empty history')
    review = instance['review']
    layers = _layers(review['periods'], review['lead_steps'])
    denominator, fees, holding = _stage_ticks(instance, layers)
    root, scale, policy = _backward(layers, review, fees, holding)
    exact, words = _propagate(layers, review, fees, holding, denominator, policy)
    if exact != Fraction(root, denominator * scale):
        raise ArithmeticError('The attained cost differs from the initial Bellman value')
    rounded = float(exact)
    initial_up, initial_down = divmod(policy[0][0][0], STRIDE)
    witness = {
        'scope': 'finite_periodic_review_inventory',
        'exact_value': {'numerator': exact.numerator, 'denominator': exact.denominator},
        'initial_action_ticks': {'upward': initial_up, 'downward': initial_down},
        'action_alphabet': ALPHABET.decode('ascii'),
        'policy_words': words,
        'support_sizes': [len(word) for word in words],
        'decoding': ('Start at (queue, z) = (0, 0). At each review sort its current support '
                     'by queue code and then z. Read one character per state. Divide its '
                     'alphabet index by 9, with quotient up and remainder down. The '
                     'oldest order is the most significant digit of the fixed-width '
                     'base-three queue. Form the three successors and merge identical '
                     'states to get the next support. Use zero actions off this support.'),
        'tie_break': 'Smallest downward ticks, then smallest upward ticks.',
    }
    return {'operation': 'finish', 'result': {
        'value': rounded, 'sense': 'min', 'claim': 'finite_optimal',
        'lower_bound': max(0.0, math.nextafter(rounded, -math.inf)),
        'upper_bound': math.nextafter(rounded, math.inf),
        'witness': witness,
        'proof': ('Exact integer backward induction minimizes over every feasible action at '
                  'every reachable review state with zero terminal value. Forward propagation '
                  'of the selected adapted policy satisfies the occupation flow equalities '
                  'and attains the same exact rational cost. The reported interval encloses '
                  'the optimum of this finite model.'),
    }}
