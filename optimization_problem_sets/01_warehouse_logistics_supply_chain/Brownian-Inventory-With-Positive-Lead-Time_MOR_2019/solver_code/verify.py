import json
import math
from fractions import Fraction

import numpy as np


_ALPHABET = '0123456789ABCDEFGHIJKLMNOPQ'
_TIE = 'Smallest downward ticks, then smallest upward ticks.'
_TIERS = {'small': (3, 4, 10, 100), 'medium': (4, 6, 13, 10000),
          'large': (3, 8, 19, 1000000)}


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _number(value):
    _require(type(value) in (int, float), 'Expected a JSON number')
    _require(type(value) is int or math.isfinite(value), 'Nonfinite number')
    return Fraction(value)


def _integer_list(raw, expected, label):
    _require(type(raw) is list and all(type(item) is int for item in raw)
             and raw == list(expected), 'Invalid ' + label)


def _dimensions(periods, lead):
    layers = []
    queues = (0,)
    low = high = 0
    divisor = 3 ** (lead - 2)
    variables = constraints = 0
    for t in range(periods):
        order_count = 3 if t + lead < periods else 1
        states = (high - low + 1) * len(queues)
        variables += states * order_count * 9
        constraints += states
        layers.append((low, high, queues, order_count))
        low -= 9
        high += 1 + max(queues) // divisor
        queues = tuple(sorted({3 * (queue % divisor) + order
                               for queue in queues for order in range(order_count)}))
    return layers, variables, constraints


def _costs(instance, layers, lead):
    p = instance['parameters']
    r = instance['review']
    lead_time = Fraction(p['lead_time'])
    step = lead_time / lead
    drift = Fraction(p['brownian_drift'])
    variance = Fraction(p['brownian_variance_rate']) * step
    gamma = Fraction(p['discount_rate'])
    _require(step > 0 and variance > 0 and gamma > 0, 'Invalid lead, variance or discount rate')
    q = Fraction(1)
    while q * q < 2 * variance:
        q *= 2
    while q * q >= 8 * variance:
        q /= 2
    _integer_list(r['stock_quantum'], (q.numerator, q.denominator), 'stock quantum')
    edge = variance / (2 * q * q)
    weights = (edge.numerator, edge.denominator - 2 * edge.numerator, edge.numerator)
    _integer_list(r['shock_weights'], weights, 'shock weights')
    _integer_list([r['up_limit'], r['down_limit']], (2, 8), 'action limits')
    x = gamma * step
    series = sum((x ** k / math.factorial(k) for k in range(5)), Fraction(0))
    beta = Fraction(min(65535, max(1, round(65536 / series))), 65536)
    _integer_list(r['discount'], (beta.numerator, beta.denominator), 'discount factor')
    profile = p['initial_profile']
    receipts = [(Fraction(item['due_time']), Fraction(item['amount']))
                for item in profile['receipts']]
    dates = [date for date, _ in receipts]
    _require(dates == sorted(dates) and all(0 < date <= lead_time and amount >= 0
                                            for date, amount in receipts), 'Invalid receipt schedule')
    start = Fraction(profile['initial_content'])
    slopes = p['holding_cost']
    shortage = Fraction(slopes['negative_slope'])
    surplus = Fraction(slopes['positive_slope'])
    up_fee = q * Fraction(p['upward_unit_cost'])
    down_fee = q * Fraction(p['downward_unit_cost'])
    _require(min(shortage, surplus, up_fee, down_fee) >= 0, 'Negative cost parameter')
    holding = []
    unit = math.lcm(up_fee.denominator, down_fee.denominator)
    for t, (low, high, _, _) in enumerate(layers):
        left, right = t * step, (t + 1) * step
        cuts = [left] + sorted({date for date in dates if left < date < right}) + [right]
        segments = [(b - a, start + drift * left + sum(
            (amount for date, amount in receipts if date <= a), Fraction(0)))
                    for a, b in zip(cuts, cuts[1:])]
        row = []
        for z in range(low - 8, high + 1):
            adjustment = q * z
            cost = Fraction(0)
            for duration, baseline in segments:
                content = baseline + adjustment
                cost += duration * max(-shortage * content, surplus * content)
            row.append(cost)
            unit = math.lcm(unit, cost.denominator)
        holding.append(row)
    fees = (int(unit * up_fee), int(unit * down_fee))
    return weights, beta, unit, fees, [[int(unit * cost) for cost in row] for row in holding]


def _exact_optimum(layers, lead, weights, beta, unit, fees, holding, record_choices):
    divisor = 3 ** (lead - 2)
    discount_step = sum(weights) * beta.denominator
    up_fee, down_fee = fees
    max_cost = max(map(max, holding)) + 2 * up_fee + 8 * down_fee
    following = None
    following_width = following_bytes = 0
    scale = 1
    choices = [None] * len(layers) if record_choices else None
    for t in reversed(range(len(layers))):
        low, high, queues, order_count = layers[t]
        width = high - low + 1
        if following is not None:
            scale *= discount_step
        ceiling = (len(layers) - t) * max_cost * scale
        cell_bytes = max(1, (ceiling.bit_length() + 7) // 8)
        holding_cost = np.array(holding[t], dtype=object) * scale
        groups = {}
        for queue in queues:
            groups.setdefault(queue % divisor, []).append(queue)
        suffixes = list(groups)
        current = {}
        actions = {}
        for begin in range(0, len(suffixes), 8):
            block = suffixes[begin:begin + 8]
            block_queues = [queue for suffix in block for queue in groups[suffix]]
            shape = (len(block_queues), width + 8)
            selected_up = np.zeros(shape, dtype=np.uint8)
            if following is None:
                post = np.broadcast_to(holding_cost, shape).copy()
            else:
                integers = []
                for suffix in block:
                    for up in range(order_count):
                        packed = following.pop(3 * suffix + up)
                        integers.extend(int.from_bytes(packed[i:i + following_bytes], 'little')
                                        for i in range(0, len(packed), following_bytes))
                raw = np.array(integers, dtype=object).reshape(len(block), order_count, following_width)
                del integers
                weighted = raw[:, :, :-2] * weights[0]
                weighted += raw[:, :, 1:-1] * weights[1]
                weighted += raw[:, :, 2:] * weights[2]
                del raw
                next_low = layers[t + 1][0]
                first = np.array([low - 8 + q // divisor - next_low - 1 for q in block_queues])
                columns = first[:, None] + np.arange(width + 8)[None, :]
                group_index = np.repeat(np.arange(len(block)), [len(groups[s]) for s in block])[:, None]
                post = weighted[group_index, 0, columns] * beta.numerator
                for up in range(1, order_count):
                    alternative = weighted[group_index, up, columns] * beta.numerator + up * up_fee * scale
                    improves = alternative < post
                    np.copyto(post, alternative, where=improves)
                    selected_up[improves] = up
                del weighted
                post += holding_cost[None, :]
            best = post[:, 8:].copy()
            selected = (selected_up[:, 8:] * 9).copy()
            for down in range(1, 9):
                left = 8 - down
                window = slice(left, left + width)
                alternative = post[:, window] + down * down_fee * scale
                improves = alternative < best
                np.copyto(best, alternative, where=improves)
                selected[improves] = selected_up[:, window][improves] * 9 + down
            if t:
                for index, queue in enumerate(block_queues):
                    current[queue] = b''.join(int(value).to_bytes(cell_bytes, 'little')
                                              for value in best[index])
            else:
                root = int(best[0, 0])
            if record_choices:
                for index, queue in enumerate(block_queues):
                    actions[queue] = selected[index].tobytes()
        _require(not following, 'Unmatched successor rows in verification')
        if record_choices:
            choices[t] = actions
        following = current
        following_width, following_bytes = width, cell_bytes
    return Fraction(root, unit * scale), choices


def _evaluate(words, layers, lead, weights, beta, unit, fees, holding, choices):
    divisor = 3 ** (lead - 2)
    probabilities = {0: 1}
    normalization = 1
    discount = Fraction(1)
    total = Fraction(0)
    codes = {char: code for code, char in enumerate(_ALPHABET)}
    for t, (low, high, _, order_count) in enumerate(layers):
        width = high - low + 1
        word = words[t]
        _require(len(word) == len(probabilities), 'Policy has wrong support size at period ' + str(t))
        _require(sum(probabilities.values()) == normalization, 'Occupation mass is not normalized')
        next_mass = {}
        has_next = t + 1 < len(layers)
        if has_next:
            next_low, next_high, next_queues, _ = layers[t + 1]
            next_width = next_high - next_low + 1
            next_queues = set(next_queues)
        stage = 0
        for key, char in zip(sorted(probabilities), word):
            mass = probabilities.pop(key)
            queue, col = divmod(key, width)
            code = codes[char]
            up, down = divmod(code, 9)
            _require(up < order_count, 'Order is ineligible at period ' + str(t))
            if choices is not None:
                _require(code == choices[t][queue][col], 'Policy disagrees with its claimed tie rule')
            stage += mass * (holding[t][col + 8 - down] + up * fees[0] + down * fees[1])
            if has_next:
                new_queue = 3 * (queue % divisor) + up
                center = low + col - down + queue // divisor - next_low
                _require(new_queue in next_queues and 1 <= center < next_width - 1,
                         'Successor outside the declared reachable states')
                middle_key = new_queue * next_width + center
                for offset, weight in zip((-1, 0, 1), weights):
                    successor = middle_key + offset
                    next_mass[successor] = next_mass.get(successor, 0) + mass * weight
        total += discount * Fraction(stage, normalization * unit)
        probabilities = next_mass
        normalization *= sum(weights)
        discount *= beta
    return total


def verify(instance, proposal, history):
    variables = constraints = 0
    computed = None
    issues = []
    try:
        _require(history == [], 'Expected empty history')
        tier, index = instance['id'].split('_')
        cases, lead, minimum, target = _TIERS[tier]
        _require(index in [format(i, '02d') for i in range(1, cases + 1)], 'Invalid case ID')
        review = instance['review']
        periods = review['periods']
        _require(type(periods) is int and periods in (minimum, minimum + 1), 'Invalid horizon')
        _require(type(review['lead_steps']) is int and review['lead_steps'] == lead, 'Invalid lead step count')
        layers, variables, constraints = _dimensions(periods, lead)
        for key, expected in (('variables', variables), ('constraints', constraints), ('target', target)):
            if type(instance[key]) is not int or instance[key] != expected:
                issues.append('Incorrect ' + key)
        _require(min(variables, constraints) >= target, 'Tier minimum is not met')
        for item in (instance, proposal):
            _require(len(json.dumps(item, ensure_ascii=True, allow_nan=False,
                                    separators=(',', ':'))) < 1000000, 'JSON size limit exceeded')
        if 'operation' in proposal:
            _require(proposal['operation'] == 'finish', 'Invalid operation')
            result = proposal['result']
        else:
            result = proposal
        claim = result['claim']
        _require(result['sense'] == 'min' and claim in ('finite_optimal', 'feasible'),
                 'Invalid objective sense or claim')
        _require(isinstance(result['proof'], str) and result['proof'].strip(), 'Missing proof description')
        reported = _number(result['value'])
        lower = None if result['lower_bound'] is None else _number(result['lower_bound'])
        upper = None if result['upper_bound'] is None else _number(result['upper_bound'])
        if claim == 'finite_optimal':
            _require(lower is not None and upper is not None, 'Missing finite-optimum bounds')
        witness = result['witness']
        _require(witness['scope'] == 'finite_periodic_review_inventory', 'Incorrect witness scope')
        _require(witness['action_alphabet'] == _ALPHABET, 'Incorrect policy alphabet')
        words = witness['policy_words']
        _require(type(words) is list and len(words) == periods, 'Incorrect number of policy layers')
        alphabet = set(_ALPHABET)
        for t, (word, (low, high, queues, _)) in enumerate(zip(words, layers)):
            _require(type(word) is str and 1 <= len(word) <= min(3 ** t, (high - low + 1) * len(queues))
                     and set(word) <= alphabet, 'Invalid policy word at period ' + str(t))
        _integer_list(witness['support_sizes'], [len(word) for word in words], 'support size list')
        up, down = divmod(_ALPHABET.index(words[0][0]), 9)
        initial = witness['initial_action_ticks']
        _integer_list([initial['upward'], initial['downward']], (up, down), 'initial action')
        exact = witness['exact_value']
        numerator, denominator = exact['numerator'], exact['denominator']
        _require(type(numerator) is int and type(denominator) is int and denominator > 0,
                 'Invalid exact objective representation')
        tie = witness.get('tie_break')
        _require(tie in (None, _TIE), 'Unknown tie rule')
        weights, beta, unit, fees, holding = _costs(instance, layers, lead)
        optimum, choices = _exact_optimum(layers, lead, weights, beta, unit, fees, holding,
                                          claim == 'finite_optimal' and tie == _TIE)
        attained = _evaluate(words, layers, lead, weights, beta, unit, fees, holding, choices)
        computed = float(attained)
        _require(math.isfinite(computed), 'Nonfinite attained objective')
        if numerator * attained.denominator != denominator * attained.numerator:
            issues.append('The witness rational objective differs from the replayed cost')
        if reported != attained and reported != Fraction(computed):
            issues.append('The reported objective differs from the replayed cost')
        if claim == 'finite_optimal' and attained != optimum:
            issues.append('The replayed policy does not attain the finite optimum')
        if lower is not None and lower > optimum:
            issues.append('Lower bound exceeds the finite optimum')
        if upper is not None and upper < optimum:
            issues.append('Upper bound is below the finite optimum')
    except (KeyError, TypeError, ValueError, AttributeError, IndexError, ArithmeticError) as error:
        issues.append(str(error) or type(error).__name__)
    return {'passed': not issues, 'issues': issues, 'value': computed,
            'variables': variables, 'constraints': constraints}
