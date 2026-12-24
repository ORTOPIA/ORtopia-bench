import os
import time
import sys
import io
import json
import base64
from pathlib import Path
from array import array
from heapq import heappush, heappop

started = time.monotonic()
budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np


def envelope(lines, capacity):
    lines.sort()
    result = []
    active = {}
    ends = []
    index = 0
    count = len(lines)
    left = 0.0
    while left < capacity:
        while ends and ends[0][0] <= left:
            del active[heappop(ends)[1]]
        while index < count and lines[index][0] <= left:
            start, end, slope, offset = lines[index]
            if end > left:
                active[index] = (slope, offset)
                heappush(ends, (end, index))
            index += 1
        right = min(capacity, lines[index][0]) if index < count else capacity
        if ends:
            if ends[0][0] < right:
                right = ends[0][0]
            best = -1e100
            for slope, offset in active.values():
                value = slope * left + offset
                if value > best + 1e-10 or (value >= best - 1e-10 and slope > winner):
                    winner, base, best = slope, offset, value
            while True:
                cut = right
                for slope, offset in active.values():
                    if slope > winner and slope * cut + offset > winner * cut + base + 1e-10:
                        cut = max(left, (base - offset) / (slope - winner))
                        next_slope, next_base = slope, offset
                if cut > left:
                    if result and result[-1][1] == left and result[-1][2] == winner and abs(result[-1][3] - base) < 1e-8:
                        result[-1] = (result[-1][0], cut, winner, base)
                    else:
                        result.append((left, cut, winner, base))
                if cut >= right:
                    break
                left = cut
                winner, base = next_slope, next_base
        left = right
    return result


def extend(previous, modes, capacity):
    candidates = previous.copy()
    for low, high, price in modes:
        last_end = -1.0
        last_value = -1e100
        last_slope = 0.0
        for start, end, slope, offset in previous:
            change = slope + price
            shift = low if change >= 0 else high
            if start + shift < capacity and end + shift > 0:
                candidates.append((start + shift, end + shift, slope, offset - change * shift))
            value = change * start + offset
            if last_end < start or last_value > value + 1e-9:
                if last_slope >= 0 and last_end >= 0:
                    candidates.append((last_end + low, last_end + high, -price, last_value))
            if change <= 0 and (last_end < start or value > last_value + 1e-9 or
                                (last_slope >= 0 and value >= last_value - 1e-9)):
                candidates.append((start + low, start + high, -price, value))
            last_end, last_value, last_slope = end, change * end + offset, change
        if last_slope >= 0:
            candidates.append((last_end + low, last_end + high, -price, last_value))
    return envelope(candidates, capacity)


def predecessor(saved, state, modes):
    segments = iter(saved)
    best = -1e100
    for start, end, slope, offset in zip(segments, segments, segments, segments):
        for low, high, price in modes:
            if end < state - high - 1e-10 or start > state - low + 1e-10:
                continue
            before = min(end, state - low) if slope + price >= 0 else max(start, state - high)
            value = slope * before + offset + price * (before - state)
            if value > best:
                best, choice = value, before
    assert best > -1e99, state
    return choice


def solve(spec, buy, sell):
    floor = spec['floor']
    capacity = spec['ceiling'] - floor
    initial = spec['initial'] - floor
    terminal = spec['terminal'] - floor
    alpha, beta = spec['alpha'], spec['beta']
    charging = (alpha * spec['pmin'], alpha * spec['pmax'])
    generating = (-beta * spec['gmax'], -beta * spec['gmin'])
    def modes(period):
        return ((*charging, float(buy[period]) / alpha), (*generating, float(sell[period]) / beta))

    previous = [(initial - 1e-11, initial + 1e-11, 0.0, 0.0)]
    history = []
    baseline = 0.0
    for period in range(len(buy)):
        if period % 1000 == 0:
            elapsed = time.monotonic() - started
            if elapsed > budget - 15 - period * 0.0001:
                break
            if period % 25000 == 0:
                print(period, len(previous), round(elapsed, 2), flush=True)
        history.append(array('d', (val for segment in previous for val in segment)))
        previous = extend(previous, modes(period), capacity)
        if period % 16 == 15:
            norm = previous[0][3]
            baseline += norm
            previous = [(start, end, slope, offset - norm) for start, end, slope, offset in previous]

    levels = np.full(len(buy) + 1, terminal)
    if not history:
        levels[0] = initial
        levels[1] = initial + charging[0]
    else:
        predicted = baseline + max(slope * terminal + offset for start, end, slope, offset in previous
                                   if start - 1e-10 <= terminal <= end + 1e-10)
        print('DP value', predicted, flush=True)
        for period in reversed(range(len(history))):
            levels[period] = predecessor(history.pop(), float(levels[period+1]), modes(period) + ((0., 0., 0.),))
        assert abs(levels[0] - initial) < 1e-8
        levels[0] = initial
    delta = np.diff(levels)
    charge = np.where(delta > 1e-7, np.clip(delta / alpha, spec['pmin'], spec['pmax']), 0.)
    discharge = np.where(delta < -1e-7, np.clip(-delta / beta, spec['gmin'], spec['gmax']), 0.)
    inventory = levels[1:] + floor
    prior = levels[:-1] + floor
    assert np.max(prior + alpha * charge) <= spec['ceiling'] + 1e-8
    assert np.min(prior - beta * discharge) >= floor - 1e-8
    assert np.max(np.abs(delta - alpha * charge + beta * discharge)) < 1e-8
    assert abs(np.sum(alpha * charge - beta * discharge) + initial - terminal) < 1e-7
    profit = float(np.sum(sell * discharge - buy * charge))
    print('profit', profit, 'elapsed', time.monotonic() - started, flush=True)
    archive = io.BytesIO()
    np.savez_compressed(archive, charge=charge, discharge=discharge, inventory=inventory,
                        on_charge=np.packbits(charge > 0), on_discharge=np.packbits(discharge > 0))
    return {'objective': profit, 'npz_base64': base64.b64encode(archive.getvalue()).decode('ascii')}


if __name__ == '__main__':
    source = Path(sys.argv[1])
    spec = json.loads(source.read_text())
    with np.load(source.parent / spec['data_file'], allow_pickle=False) as data:
        result = solve(spec, data['buy'], data['sell'])
    Path(sys.argv[2]).write_text(json.dumps(result))
