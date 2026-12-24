import base64
import io
import itertools
import json
import math
import os
import random
import sys
import time

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np
from scipy.optimize import linear_sum_assignment


class Instance:
    def __init__(self, filename):
        with open(filename) as source:
            info = json.load(source)
        with np.load(os.path.join(os.path.dirname(filename), info['data_file']), allow_pickle=False) as data:
            self.duration = data['duration'].astype(int)
            self.wait = data['wait'].astype(int)
            self.price = data['price']
        self.n = info['patients']
        self.k = info['showups']
        self.cut = self.n - self.k
        self.horizon = info['horizon']
        self.big_m = info['big_m']
        self.rate = info['overtime_cost']
        self.epsilon = (1.0 + 1e-8) / self.big_m
        order = np.lexsort((self.wait, self.duration))
        self.short = order[:self.k]
        self.long = order[self.k:]
        self.overtime_base = int(self.duration.sum()) - self.horizon


def gaps(inst, durations, appointments, attend):
    workload = np.concatenate((np.zeros((*attend.shape[:-1], 1)), np.cumsum(attend * durations, axis=-1)), axis=-1)
    offset = appointments - workload
    previous = np.concatenate((np.zeros((*attend.shape[:-1], 1)), np.maximum.accumulate(offset[..., :-1], axis=-1)), axis=-1)
    return np.maximum(offset - previous, 0)


def prefix_times(inst, perm, final_slack=15):
    end = inst.cut
    starts = np.r_[0, np.cumsum(inst.duration[perm[:end]])]
    lower = starts - inst.wait[perm[:end + 1]]
    lower[0] = 0
    lower[-1] = starts[-1] - final_slack
    units = np.arange(1, max(lower) + 1)
    first = np.searchsorted(starts, units)
    last = np.searchsorted(np.maximum.accumulate(lower), units)
    placement = first.copy()
    for step in range(1, int(max(last-first, default=0)) + 1):
        new = np.minimum(first + step, last)
        better = inst.price[new] < inst.price[placement]
        placement[better] = new[better]
    values = np.cumsum(np.bincount(placement, minlength=end + 1))
    values[-1] = lower[-1]
    return values


class PrefixOptimizer:
    def __init__(self, inst, pool, final_patient, final_slack):
        self.inst = inst
        self.pool = list(pool)
        self.last = final_patient
        self.slack = final_slack
        self.best_order = None
        self.best = math.inf
        self.rng = random.Random(9104 + final_patient * 29 + final_slack)
        self.size = inst.cut
        unit_price = inst.price
        axis = np.arange(max(max(inst.duration), max(inst.wait)) + 1, dtype=np.int16)
        self.width = len(axis)
        old_dur, dur, wait, next_wait = np.ix_(axis, axis, axis, axis)
        must = np.maximum(0, old_dur - wait)
        must_next = np.maximum(must, np.clip(old_dur + dur - next_wait, 0, old_dur))
        self.table = [None]
        for pos in range(1, self.size-1):
            first, second, third = unit_price[pos:pos+3]
            first_two = min(first, second)
            all_three = min(first_two, third)
            self.table.append((must*first + (must_next-must)*first_two + (old_dur-must_next)*all_three).ravel().tolist())
        rel = np.maximum(old_dur + dur - final_slack, old_dur - wait)
        total = np.minimum(old_dur, rel)
        first, second = unit_price[self.size-1:self.size+1]
        tail = must*first + (total-must)*min(first, second) + np.maximum(0, rel-old_dur)*second
        self.table.append(np.broadcast_to(tail, (self.width,)*4).ravel().tolist())
        self.encoded = [(int(length)*self.width**3, int(length)*self.width**2 + int(promise)*self.width, int(promise))
                        for length, promise in zip(inst.duration, inst.wait)]

    def improve(self, steps, temperature=2.5, restart=False):
        inst, size, rng = self.inst, self.size, self.rng
        if self.best_order is None or restart:
            order = self.pool[:]
            rng.shuffle(order)
            order.append(self.last)
        else:
            order = self.best_order[:]
        order.append(0)
        enc = self.encoded
        left, center, right = map(list, zip(*(enc[value] for value in order)))
        lookup = self.table
        def term(position):
            return lookup[position][left[position-1] + center[position] + right[position+1]]
        current = sum(term(position) for position in range(1, size))
        beta = math.log(max(temperature, .080001) / .08) / max(1, steps)
        for iteration in range(steps):
            pick_a, pick_b = rng.randrange(size-1), rng.randrange(size-1)
            if pick_a == pick_b or enc[order[pick_a]] == enc[order[pick_b]]:
                continue
            affected = set(range(max(1,pick_a-1), min(size,pick_a+3)))
            affected.update(range(max(1,pick_b-1), min(size,pick_b+3)))
            old = sum(term(position) for position in affected)
            left[pick_a], left[pick_b] = left[pick_b], left[pick_a]
            center[pick_a], center[pick_b] = center[pick_b], center[pick_a]
            right[pick_a], right[pick_b] = right[pick_b], right[pick_a]
            diff = sum(term(position) for position in affected)-old
            if diff <= 0 or rng.random() < math.exp(-diff / (temperature*math.exp(-iteration*beta))):
                order[pick_a], order[pick_b] = order[pick_b], order[pick_a]
                current += diff
                if current < self.best-1e-8:
                    self.best = current
                    self.best_order = order[:-1]
            else:
                left[pick_a], left[pick_b] = left[pick_b], left[pick_a]
                center[pick_a], center[pick_b] = center[pick_b], center[pick_a]
                right[pick_a], right[pick_b] = right[pick_b], right[pick_a]
        if self.best_order is None:
            self.best_order, self.best = order[:-1], current
        return np.array(self.best_order, dtype=int)


class BreakpointSolver:
    def __init__(self, inst, duration, threshold):
        self.inst = inst
        self.n = inst.n
        self.threshold = threshold
        all_bits = (1 << (inst.n+1))-1
        full = [all_bits] * inst.n
        weighted = duration[:, None] * inst.price[None, :]
        good_show = weighted <= threshold+1e-8
        good_miss = weighted >= threshold-1e-8
        self.own_show, self.own_miss = np.diag(good_show).copy(), np.diag(good_miss).copy()
        def bits(row):
            return int.from_bytes(np.packbits(row, bitorder='little').tobytes(), 'little')
        self.show = [full[pos] if good_show[pos,-1] else bits(good_show[pos]) for pos in range(inst.n)]
        self.miss = [full[pos] if good_miss[pos,-1] else bits(good_miss[pos]) for pos in range(inst.n)]
        self.needs_show = ~good_show[:, -1]
        self.needs_miss = ~good_miss[:, -1]

    def solve(self, mask, row, materialize=False):
        length = self.n
        viable = 1 << length
        pending = [viable] * (length+1) if materialize else None
        need = np.where(mask, self.needs_show, self.needs_miss)
        must = row[:length] > 0
        own = np.where(mask, self.own_show, self.own_miss) | ~need
        for pos in range(length-1, -1, -1):
            if not must[pos]:
                keep = viable if not need[pos] else viable & (self.show[pos] if mask[pos] else self.miss[pos])
            else:
                keep = 0
            viable = keep | ((1 << pos) if own[pos] else 0)
            if not viable:
                return None
            if materialize:
                pending[pos] = viable
        if not materialize:
            return True
        result = np.full(length, length, dtype=np.int32)
        idle = row.copy()
        for pos in range(length):
            first = viable.bit_length()-1
            if need[pos]:
                result[pos] = first
            if pos == first:
                if idle[pos] < self.inst.epsilon:
                    idle[pos] = self.inst.epsilon
                viable = pending[pos+1]
        return result, idle


def basic(inst, order=None, appointments=None):
    if order is None:
        order = np.r_[inst.long, inst.short]
    lengths = inst.duration[order]
    if appointments is None:
        appointments = np.r_[0, np.cumsum(lengths)[:-1], inst.horizon]
    mask = np.arange(inst.n) >= inst.cut
    attend = np.broadcast_to(mask, (inst.n+1, inst.n)).copy()
    idle = gaps(inst, lengths, appointments, attend)
    bp = np.full((inst.k+1, inst.n), inst.n, dtype=np.int32)
    return decisions(inst, order, appointments, attend, idle, bp)


def decisions(inst, order, appointments, attend, idle, bp):
    lengths = inst.duration[order]
    service = np.cumsum((attend[:inst.n]*lengths)[:, ::-1], axis=1)[:, ::-1].diagonal()
    overtime = np.r_[np.maximum(0, appointments[:-1]+service-inst.horizon), 0.]
    charge = np.cumsum(idle*inst.price, axis=1).diagonal() + inst.rate*overtime - idle[:, 0]*inst.price[0]
    assignment = np.eye(inst.n, dtype=np.int8)[order]
    return dict(assignment=assignment, attend=attend.astype(np.int8), appointment=appointments,
                idle=idle, overtime=overtime, breakpoint=bp, epigraph=np.array([max(charge)]))


def validate(inst, arrays):
    assignment = arrays['assignment']
    assert np.all((assignment==1)|(assignment==0)) and np.all(assignment.sum(axis=0)==1) and np.all(assignment.sum(axis=1)==1)
    order = assignment.argmax(axis=1)
    attend, appointments, idle, overtime, bp = (arrays[key] for key in ('attend','appointment','idle','overtime','breakpoint'))
    length, waiting = inst.duration[order], inst.wait[order]
    count, cut = inst.n, inst.cut
    atol = 1e-8
    assert np.all((attend==0)|(attend==1)) and np.all(attend.sum(axis=1)==inst.k)
    assert not np.tril(attend[:cut], -1).any() and np.triu(attend[cut:count, cut:] == 0).sum()==0
    assert appointments[0]==0 and appointments[-1]==inst.horizon and min(appointments)>=0
    assert np.all(idle+atol >= gaps(inst, length, appointments, attend))
    assert np.all(idle[:, 0:count-1].sum(axis=1) <= inst.horizon+atol)
    workload = (attend*length).cumsum(axis=1)
    offset = appointments[:-1] - np.c_[np.zeros(count+1), workload[:, :-1]]
    max_offset = np.maximum.accumulate(offset, axis=1)
    assert np.max(np.abs(offset[:, 1:]-max_offset[:, :-1])) <= inst.big_m+atol
    assert np.all(bp >= np.arange(count)) and np.all(bp <= count)
    for label in range(count+1):
        showing = attend[label].astype(bool)
        weighted = length
        if label >= cut:
            marks = bp[label-cut]
            real = marks < count
            assert np.all(idle[label, marks[real]]+atol >= 1./inst.big_m)
            prefix_sum = np.r_[0., idle[label].cumsum()]
            assert np.all(prefix_sum[marks[real]] - prefix_sum[np.flatnonzero(real)] <= atol)
            weighted = length * inst.price[marks]
        assert max(weighted[showing]) <= min(weighted[~showing])+atol
        assert max(weighted)-min(weighted) <= inst.big_m+atol
        if label < count:
            assert overtime[label]+atol >= appointments[label]+length[label:] @ showing[label:] - inst.horizon
    for final in range(1, count):
        total = 0
        for first in range(final-1, -1, -1):
            total += length[first]
            interval = total if final-first < inst.k else np.sort(length[first:final])[-(inst.k-1):].sum()
            assert appointments[first]+interval-appointments[final] <= waiting[final]+atol
    assessed = np.cumsum(idle*inst.price, axis=1).diagonal() - inst.price[0]*idle[:,0] + overtime*inst.rate
    assert max(assessed) <= arrays['epigraph'][0]+atol
    return float(max(assessed))


def export(inst, target, arrays):
    objective = validate(inst, arrays)
    stream = io.BytesIO()
    np.savez_compressed(stream, **arrays)
    record = {'npz_base64': base64.b64encode(stream.getvalue()).decode('ascii'), 'objective': objective}
    with open(target+'.tmp', 'w') as handle:
        json.dump(record, handle, separators=(',', ':'))
    os.replace(target+'.tmp', target)
    print(f'incumbent {objective:.8f}', file=sys.stderr, flush=True)
    return objective


def fill_tail(inst, prefix, rng, force_long, threshold, terminal_slack, attempt):
    cut, n = inst.cut, inst.n
    remaining = np.flatnonzero(~np.isin(np.arange(n), prefix))
    p = inst.duration[remaining]
    w = inst.wait[remaining]
    places = np.arange(cut, n)
    price = inst.price
    caps = np.full(len(places), price[-1])
    slack = np.full(len(places), 3, dtype=int)
    if threshold < 24 and attempt % 4 < 3:
        cps = [60,74,110,149]
        grades = {60: int(rng.choice([12,13,13,14,14,15])),
                  74: int(rng.choice([7,8,8,9,9,10,10,11])),
                  110: int(rng.choice([3,3,4,5,6])), 149: 3}
        levels = [terminal_slack] + [grades[point] for point in cps]
    elif attempt % 6 == 0 and threshold >= 12*price[-1]-1e-8:
        cps = [n-4]
        levels = [terminal_slack, 3]
    else:
        if threshold < 20:
            cps = [60, 74, int(rng.choice([128,137,138,145,146,149,150]))]
        elif threshold < 31.475:
            cps = [int(rng.choice([60, 62, 63, 65, 68, 74])), int(rng.choice([74,77,78,92,96,98,104,110])), int(rng.choice([128,137,138,145,146,149,150]))]
        else:
            cps = [int(rng.choice([60,62,63,68,74,77,78])), int(rng.choice([92,96,98,104,110,112,122])), int(rng.choice([128,137,138,145,146,149,150]))]
        cps = sorted(set(pos for pos in cps if cut < pos < n))
        levels = [terminal_slack, int(rng.choice([9,10,11,12,13])), int(rng.choice([3,4,5,6,7,8])), 3]
    previous = cut
    for block, endpoint in enumerate(cps):
        caps[previous-cut:endpoint-cut+1] = min(price[endpoint], price[-1])
        slack[previous-cut:endpoint-cut] = min(terminal_slack, levels[block])
        previous = endpoint
    slack[previous-cut:] = min(terminal_slack, levels[len(cps)])
    for point in cps:
        if slack[point-cut] < slack[point-cut-1]:
            caps[point-cut] = min(price[point], price[-1])
    caps[0] = max(caps[0], min(price[cut], price[-1]))
    slack[0] = terminal_slack
    allowed = (w >= slack[:,None]) & (p*caps[:,None] <= threshold+1e-8)
    if force_long is not None and attempt%5 != 1:
        long_column = remaining == force_long
        allowed[:,long_column] = ((w[long_column] >= slack) & (p[long_column]*price[places] <= threshold+1e-8))[:,None]
    noise = rng.random((len(places),len(remaining)))
    row_bias = np.zeros(len(places))
    row_bias[1:13] = rng.uniform(0,.13, size=min(12,len(row_bias)-1))
    primary = noise - row_bias[:,None] * (w-slack[:,None])
    early_pref = np.zeros(len(places))
    early_pref[:12] = rng.uniform(-.1,.12,len(early_pref[:12]))
    primary += early_pref[:,None]*p
    for pos in [55,56,58,61,64,67,73]:
        primary[pos-cut] -= rng.uniform(.04,.26)*(p >= 8)
    primary[~allowed] = 10000
    rows, columns = linear_sum_assignment(primary)
    if not allowed[rows, columns].all():
        return None
    order = np.r_[prefix, remaining[columns]]
    for first, last in zip([max(cut+15,74)]+cps, cps+[n-1]):
        first = max(first+1, cut+15)
        if first < last and force_long not in order[first:last]:
            group = order[first:last].copy()
            group = group[np.argsort(inst.wait[group], kind='stable')]
            floor = inst.wait[group]
            good = np.all(inst.duration[group]*caps[first-cut:last-cut] <= threshold+1e-8)
            if good and np.all(floor >= slack[first-cut:last-cut]):
                order[first:last] = group
    early = prefix_times(inst, order, terminal_slack)
    start = np.r_[0, np.cumsum(inst.duration[order])]
    for local in range(len(slack)-1,-1,-1):
        pos = local+cut
        if pos >= cut+1 and pos not in cps:
            inherited = slack[local+1] if local+1<len(slack) and pos+1 not in cps else 15
            slack[local] = max(slack[local], min(inst.wait[order[pos]], inherited))
    appointments = np.r_[early[:-1], start[cut:-1]-slack, inst.horizon]
    return order, appointments


def prefix_masks(inst, lengths, appointments, base, bp_solver, rng, cap):
    stop = inst.cut-1
    eligible = np.arange(stop)[(bp_solver.own_show | ~bp_solver.needs_show)[:stop]]
    answer = {0: [()]}
    if not len(eligible):
        return answer
    for count in range(1,min(cap,len(eligible))+1):
        size = math.comb(len(eligible),count)
        if size <= 650:
            options = np.array(list(itertools.combinations(eligible,count)), dtype=int)
        else:
            seed = np.stack([rng.choice(eligible,count,replace=False) for _ in range(320)])
            extended = [tuple(sorted((*opt, position))) for opt in answer[count-1][:9]
                        for position in eligible if position not in opt]
            options = np.unique(np.vstack((np.sort(seed,axis=1), np.array(extended,dtype=int))),axis=0)
        mask = np.broadcast_to(base,(len(options),len(base))).copy()
        mask[np.arange(len(mask))[:,None],options] = True
        score = gaps(inst,lengths,appointments,mask)[:,1:inst.cut+1] @ inst.price[1:inst.cut+1]
        keep = np.argsort(score)[:(12 if inst.cut < 60 else 8)]
        answer[count] = list(map(tuple,options[keep]))
    return answer


def local_attendance(inst, order, appointments, threshold, score, critical, idle, attended, marks):
    n, cut = inst.n, inst.cut
    lengths = inst.duration[order]
    calculator = BreakpointSolver(inst, lengths, threshold)
    show = calculator.own_show | ~calculator.needs_show
    miss = calculator.own_miss | ~calculator.needs_miss
    suffix = np.r_[np.logical_and.accumulate(show[::-1])[::-1], True]
    if not suffix[cut:cut+15].any() and suffix[cut:].sum() < 10:
        return
    start = np.r_[0, lengths.cumsum()]
    t = start[:-1]-appointments[:-1]
    width = int(max(t)+max(lengths)+1)
    offsets = np.arange(width)
    costs = np.full((cut+1,width),np.inf)
    costs[0,0] = 0
    predecessor = np.zeros((n,cut+1,width),dtype=np.int16)
    late_ot = np.maximum(0,inst.overtime_base-t[cut:])*inst.rate
    for pos in range(n+1):
        if pos < n:
            pivot = int(t[pos])
            natural = np.maximum(0,offsets-pivot)
        else:
            natural = np.maximum(0,offsets-(int(start[n])-inst.horizon))
        rate = inst.price[pos] if pos else 0.
        potential = costs + rate*natural
        if pos>=cut and suffix[pos] and score[pos-cut]>critical+0.002:
            possible = potential[cut].copy()
            if pos<n and calculator.needs_show[pos]:
                possible[:pivot+1] += inst.epsilon*rate
            finish = int(np.argmin(possible))
            value = possible[finish]+(late_ot[pos-cut] if pos<n else 0.)
            if value < score[pos-cut]-1e-8:
                mask = np.ones(n,dtype=bool)
                absent, deficit = cut, finish
                for before in range(pos-1,-1,-1):
                    parent = predecessor[before,absent,deficit]
                    if parent<0:
                        mask[before] = False
                        deficit = -parent-1
                        absent -= 1
                    else:
                        deficit = parent
                support = calculator.solve(mask,gaps(inst,lengths,appointments,mask),True)
                if support is not None:
                    value = float(support[1][1:pos+1] @ inst.price[1:pos+1])+(late_ot[pos-cut] if pos<n else 0.)
                    if value < score[pos-cut]-1e-8:
                        score[pos-cut] = value
                        idle[pos-cut], attended[pos-cut], marks[pos-cut] = support[1], mask, support[0]
        if pos == n:
            break
        length = int(lengths[pos])
        nextcost = np.full_like(costs,np.inf)
        pred = predecessor[pos]
        collapse = potential[:,pivot:]
        choose_gap = np.argmin(collapse, axis=1)+pivot
        collapsed = potential[np.arange(cut+1),choose_gap]
        if show[pos]:
            extra = rate*inst.epsilon*calculator.needs_show[pos]
            nextcost[:,:pivot] = potential[:,:pivot]+extra
            pred[:,:pivot] = offsets[:pivot]
            nextcost[:,pivot] = collapsed + np.where(choose_gap==pivot,extra,0.)
            pred[:,pivot] = choose_gap
        if miss[pos]:
            extra = rate*inst.epsilon*calculator.needs_miss[pos]
            branch = np.empty((cut,pivot+1))
            branch[:,:pivot] = potential[:-1,:pivot]+extra
            branch[:,pivot] = collapsed[:-1]+np.where(choose_gap[:-1]==pivot,extra,0.)
            target = nextcost[1:,length:length+pivot+1]
            parent = pred[1:,length:length+pivot+1]
            improved = branch<target
            target[improved] = branch[improved]
            links = np.broadcast_to(-(offsets[:pivot+1]+1),parent.shape).copy()
            links[:,pivot] = -(choose_gap[:-1]+1)
            parent[improved] = links[improved]
        costs = nextcost


def complete(inst, order, appointments, threshold, best, rng, effort=1):
    n, cut = inst.n, inst.cut
    lengths = inst.duration[order]
    actual = np.arange(n)>=cut
    calculator = BreakpointSolver(inst,lengths,threshold)
    base_gap = gaps(inst,lengths,appointments,actual)
    bp = calculator.solve(actual,base_gap,True)
    if bp is None:
        return None
    late_ot = np.r_[np.maximum(0,appointments[cut:n]+np.cumsum(lengths[::-1])[::-1][cut:]-inst.horizon)*inst.rate, 0.]
    def cumprice(idle):
        return np.cumsum(idle[...,1:]*inst.price[1:], axis=-1)[...,cut-1:]
    basecost = cumprice(bp[1])+late_ot
    critical = basecost[0]
    if critical >= best-1e-7:
        return None
    score = basecost.copy()
    attended = np.broadcast_to(actual,(inst.k+1,n)).copy()
    idle = np.broadcast_to(bp[1],(inst.k+1,n+1)).copy()
    marks = np.broadcast_to(bp[0],(inst.k+1,n)).copy()
    for target_threshold in [12*inst.price[-1], 11*inst.price[-1], 13*inst.price[-1]]:
        if max(score) > critical + 0.008:
            local_attendance(inst, order, appointments, target_threshold, score, critical, idle, attended, marks)
    if max(score) > critical + 0.008:
        early_beam = prefix_masks(inst,lengths,appointments,actual,calculator,rng,6)
        use = min(inst.k, 17 if effort>1 else 11)
        pool = np.arange(cut,cut+use)
        for count, adds in early_beam.items():
            if not count:
                continue
            combos = []
            for last in range(count-1,use):
                size = math.comb(last,count-1)
                if size <= (110 if effort>1 else 42):
                    choices = list(itertools.combinations(pool[:last],count-1))
                else:
                    choices = [tuple(rng.choice(pool[:last],count-1,replace=False)) for _ in range(85 if effort>1 else 26)]
                combos.extend((*chosen,pool[last]) for chosen in choices)
            if not combos:
                continue
            removed = np.repeat(np.array(combos,dtype=int),len(adds),axis=0)
            filled = np.tile(np.array(adds,dtype=int),(len(combos),1))
            for block in range(0,len(removed),700):
                poss = slice(block,block+700)
                num = len(removed[poss])
                masks = np.broadcast_to(actual,(num,n)).copy()
                index = np.arange(num)[:,None]
                masks[index,removed[poss]] = False
                masks[index,filled[poss]] = True
                start = removed[poss,-1]+1-cut
                new_gap = gaps(inst,lengths,appointments,masks)
                lo = cumprice(new_gap)+late_ot
                differences = np.where(np.arange(inst.k+1) >= start[:,None], score-lo, -np.inf)
                useful = np.flatnonzero(np.max(differences,axis=1)>1e-8)
                quality = np.min(np.where(np.arange(inst.k+1)>=start[:,None],lo-score,np.inf),axis=1)
                for option in useful[np.argsort(quality[useful])]:
                    left = start[option]
                    interested = (score[left:] > lo[option,left:]+1e-8) & (score[left:] > critical+0.002)
                    if not interested.any():
                        continue
                    support = calculator.solve(masks[option],new_gap[option],True)
                    if support is None:
                        continue
                    values = cumprice(support[1])+late_ot
                    select = np.flatnonzero(interested & (values[left:] < score[left:]-1e-8)) + left
                    score[select] = values[select]
                    idle[select] = support[1]
                    marks[select] = support[0]
                    attended[select] = masks[option]
                if max(score) <= critical+0.008:
                    break
            if max(score) <= critical+0.008:
                break
    if max(score) >= best-1e-7:
        return None
    early_mask = np.zeros(n,dtype=bool)
    suffix = np.arange(cut-1,n)
    early_mask[suffix[np.argsort(lengths[suffix],kind='stable')[:inst.k]]] = True
    early_gap = gaps(inst,lengths,appointments,early_mask)
    return decisions(inst, order, appointments,
                     np.vstack((np.broadcast_to(early_mask,(cut,n)),attended)),
                     np.vstack((np.broadcast_to(early_gap,(cut,n+1)),idle)), marks)


def polish(inst, arrays, seconds):
    if seconds <= 1:
        return arrays
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    n, cut = inst.n, inst.cut
    order = arrays['assignment'].argmax(axis=1)
    lengths = inst.duration[order]
    starts = np.r_[0,lengths.cumsum()]
    old = arrays['appointment']
    av = arrays['attend'].astype(bool)
    idle = arrays['idle']
    bp = arrays['breakpoint']
    naturals = gaps(inst,lengths,old,av)
    forced_float = (idle-naturals) > 1e-9
    must_mark = np.zeros_like(forced_float)
    for label in range(cut,n+1):
        chosen = bp[label-cut]
        must_mark[label,chosen[chosen<n]] = True
    rows, cols, coeff, limits = [], [], [], []
    def add(values, bound):
        index = len(limits)
        for column, value in values.items():
            if abs(value)>1e-12:
                rows.append(index)
                cols.append(column)
                coeff.append(value)
        limits.append(bound)
    for label in range(n+1):
        cum = np.r_[0,(av[label]*lengths).cumsum()]
        charge = {n+1:-1.}
        constant = 0.
        latest = 0
        for pos in range(1,n+1):
            served = cum[pos]-cum[latest]
            if naturals[label,pos] > 1e-9:
                required = inst.epsilon if must_mark[label,pos] and not forced_float[label,pos] else 0.
                add({latest:1.,pos:-1.},-served-required)
                if pos<=label:
                    rate = inst.price[pos]
                    charge[pos] = charge.get(pos,0.)+rate
                    charge[latest] = charge.get(latest,0.)-rate
                    constant -= rate*served
                latest = pos
            else:
                add({pos:1.,latest:-1.},served)
            if pos<=label and forced_float[label,pos]:
                constant += inst.price[pos]*inst.epsilon
        add(charge,-constant)
        if label<n:
            charge = charge.copy()
            charge[label] = charge.get(label,0.)+inst.rate
            add(charge,-constant-inst.rate*(cum[-1]-cum[label]-inst.horizon))
    matrix = csr_matrix((coeff,(rows,cols)),shape=(len(limits),n+2))
    bounds = [(max(0,int(starts[pos]-inst.wait[order[pos]])),int(starts[pos])) for pos in range(n)]
    bounds[:1] = [(0,0)]
    bounds.extend([(inst.horizon,inst.horizon),(0,float(arrays['epigraph'][0]))])
    objective = np.r_[np.zeros(n+1),1.]
    result = linprog(objective, A_ub=matrix, b_ub=limits, bounds=bounds, method='highs',
                     options={'time_limit':min(10.,seconds-.5),'primal_feasibility_tolerance':1e-9})
    if not result.success:
        return arrays
    new = result.x[:n+1]
    true_idle = gaps(inst,lengths,new,av)
    true_idle[forced_float|must_mark] = np.maximum(inst.epsilon,true_idle[forced_float|must_mark])
    candidate = decisions(inst,order,new,av,true_idle,bp)
    if candidate['epigraph'][0] < arrays['epigraph'][0]-1e-7:
        try:
            validate(inst,candidate)
        except AssertionError:
            return arrays
        return candidate
    return arrays


def main():
    started = time.monotonic()
    seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    deadline = started + max(0, seconds - min(35,max(4,seconds//12)))
    filename, target = sys.argv[1:3]
    inst = Instance(filename)
    best = export(inst,target,basic(inst))
    if time.monotonic() >= deadline:
        return
    cut = inst.cut
    rng = np.random.default_rng(312071)
    best_prefix = {}
    reserve_options = sorted(set(inst.duration[inst.long]),reverse=True)
    states = [(4,16),(6,16),(5,16),(8,16),(4,16),(7,16),(3,13),(3,12),(4,15),(9,16),(4,14),(4,13)]
    states = [(length,reserved) for length,reserved in states if reserved in reserve_options and length in inst.duration[inst.short]]
    for iteration in itertools.count():
        if time.monotonic() >= deadline:
            break
        length, reserved = states[iteration % len(states)]
        wave = iteration//len(states)
        if wave >= 1 and iteration % 3 != 0:
            length, reserved = states[int(rng.choice(min(7,len(states))))]
        group = inst.short[inst.duration[inst.short]==length]
        p53 = int(group[np.argmax(inst.wait[group])])
        group = inst.long[inst.duration[inst.long]==reserved]
        q = int(group[np.argmin(inst.wait[group])])
        pool = inst.long[inst.long!=q]
        if reserved != 16 and length > 4 and wave > 0:
            continue
        threshold = min(float(inst.price[cut-1]*length), float(inst.price[-1]*min(inst.duration[pool])))
        terminal_slack = 15 if wave<=3 or wave%5 else int(rng.choice([13,14,15]))
        key = (length,reserved,terminal_slack)
        if key not in best_prefix:
            ref = PrefixOptimizer(inst,pool,p53,terminal_slack)
            order = ref.improve(36000)
            best_prefix[key] = (ref.best,order)
        elif wave % 2 == 0:
            ref = PrefixOptimizer(inst,pool,p53,terminal_slack)
            ref.best, last = best_prefix[key]
            ref.best_order = last.tolist()
            order = ref.improve(45000,temperature=float(rng.choice([1.,2.5,4.,8.])),restart=wave%8==6)
            best_prefix[key] = (ref.best,order)
        else:
            order = best_prefix[key][1]
        lower = best_prefix[key][0]+inst.rate*(inst.overtime_base-terminal_slack)
        if lower >= best+.05:
            continue
        if os.environ.get('ORTOPIA_DEBUG'):
            print(f'candidate {iteration} {key} prefix {lower:.5f} best {best:.5f}',file=sys.stderr,flush=True)
        for attempt in range(10 if wave == 0 else 18):
            if time.monotonic() >= deadline:
                break
            tail = fill_tail(inst,order,rng,q,threshold,terminal_slack,attempt+wave)
            if tail is None:
                continue
            candidate = complete(inst,*tail,threshold,best,rng,effort=1+(wave>=1))
            if candidate is None:
                continue
            if candidate['epigraph'][0] < best-1e-7:
                best = export(inst,target,candidate)
                candidate = polish(inst,candidate,deadline-time.monotonic())
                if candidate['epigraph'][0] < best-1e-7:
                    best = export(inst,target,candidate)
            if best <= lower+0.015:
                break


if __name__ == '__main__':
    main()
