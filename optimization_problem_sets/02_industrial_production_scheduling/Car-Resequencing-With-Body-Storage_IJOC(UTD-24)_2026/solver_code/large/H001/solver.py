import os, sys, time, json, base64, io
from pathlib import Path

start = time.monotonic()
seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = start + max(0, seconds - min(45, max(3, seconds * .06)))
for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[key] = '1'
import numpy as np

source, destination = map(Path, sys.argv[1:])
spec = json.loads(source.read_text())
data = np.load(source.parent / spec['data_file'], allow_pickle=False)
body, color = data['body'], data['color']
req = data['requirements'].astype(np.float32)
count = spec['cars']
alpha, beta, gamma = spec['weights']
limit = spec['paint_limit']
rate = req.mean(axis=0, dtype=np.float64)
increments = req - rate
types = body * spec['colors'] + color
classes = np.arange(spec['colors'] * spec['bodies'])
bodies, colors = divmod(classes, spec['colors'])
edge = np.zeros((len(classes)+1, len(classes)+1), dtype=np.float32)
edge[:-1,:-1] = alpha*(bodies[:,None]!=bodies) + beta*(colors[:,None]!=colors)
costs = edge.astype(int).tolist()
rng = np.random.default_rng(483)


def segment(order, left=-1, right=-1, left_run=0, right_run=0):
    """Shortest path over rotated intervals, remembering the terminal paint run."""
    size = len(order)
    paints = color[order].tolist()
    codes = types[order].tolist()
    codes.append(left)
    table = [{} for _ in range(size+1)]
    table[0][left_run] = (0, None, None)
    for first in range(size-1):
        if not table[first]:
            continue
        prev = codes[first-2] if first else left
        initial = paints[first]
        inside = 0
        head = tail = 1
        for last in range(first+1, min(size,first+22)):
            if last > first+1:
                inside += costs[codes[last-2]][codes[last-1]]
                tail = tail+1 if paints[last-1]==paints[last-2] else 1
                if head == last-first-1 and paints[last-1]==initial:
                    head += 1
                if tail > limit:
                    break
            moved = codes[last]
            addition = inside + costs[prev][moved] + costs[moved][codes[first]]
            match = prev >= 0 and prev % spec['colors'] == paints[last]
            for run, (value, _, __) in table[first].items():
                lead = run+1 if match else 1
                if lead > limit:
                    continue
                final = tail
                if paints[last] == initial:
                    if lead+head > limit:
                        continue
                    if head == last-first:
                        final += lead
                target = table[last+1]
                total = value+addition
                if final not in target or target[final][0] > total:
                    target[final] = total, first, run
    choices = [(entry[0]+costs[codes[size-2]][right],run) for run,entry in table[size].items()
               if right<0 or right%spec['colors']!=paints[size-2] or run+right_run<=limit]
    if not choices:
        return 1e10, []
    value, run = min(choices)
    blocks = []
    end = size
    while end:
        _, first, run = table[end][run]
        blocks.append(end-first)
        end = first
    return value, blocks[::-1]


def schedule(order, blocks):
    position = np.arange(count,dtype=np.int64)-1
    ends = np.cumsum(blocks)
    begins = ends-blocks
    position[begins] = ends-1
    lane = np.ones(count,dtype=np.int64)
    lane[begins] = 0
    release = np.arange(count,dtype=np.int32)
    release[begins] = ends
    release[release==count] = -1
    return order[position], position, lane, release


def export(order, blocks):
    upstream, position, lane, release = schedule(order, blocks)
    indices = np.arange(count)
    assert np.array_equal(np.sort(upstream),indices)
    assert np.array_equal(np.sort(position),indices)
    assert np.array_equal(upstream[np.argsort(position)],order)
    assert np.all((release==indices) | (position>indices))
    active = release>=0
    assert np.all(release[active]>=indices[active])
    assert np.array_equal(np.sort(release[active]),indices[1:])
    assert np.all(position[active]==release[active]-1)
    for track in range(spec['lanes']):
        use = lane==track
        assert np.all(np.diff(position[use])>0)
        exits = np.bincount(release[use & active],minlength=count)
        load = np.cumsum(use.astype(int)-exits)
        assert load.min()>=0 and load.max()<=spec['lane_capacity']
    body_change = (np.diff(body[upstream])!=0).astype(float)
    color_change = (np.diff(color[upstream])!=0).astype(float)
    assert np.all(np.convolve(color_change,np.ones(limit),'valid')>0)
    option_deviation = abs(req[order].cumsum(0,dtype=float)-(indices+1)[:,None]*rate)
    objective = alpha*body_change.sum()+beta*color_change.sum()+gamma*option_deviation.sum()
    archive = io.BytesIO()
    np.savez_compressed(archive,upstream=upstream,position=position,lane=lane,release=release,
                        body_change=body_change,color_change=color_change,option_deviation=option_deviation)
    temp = destination.with_suffix('.partial')
    temp.write_text(json.dumps(dict(npz_base64=base64.b64encode(archive.getvalue()).decode(),objective=objective)))
    temp.replace(destination)
    print(round(time.monotonic()-start,2), 'objective', objective, 'changes',body_change.sum(),color_change.sum(),flush=True)
    return objective


def beam(pool, initial, width, weight, noise, reverse=False):
    """Track the cheapest insertion of a future held car for each possible type."""
    length = len(pool)
    requirements = req[pool]
    codes = types[pool]
    drift = rate.astype('f')
    residual = initial.astype('f')[None,:]
    unused = np.zeros((1,length),dtype='f')
    paths = np.empty((1,0),np.int32)
    option = ordinary = closed = np.zeros(1,dtype='f')
    previous = penultimate = np.array([-1])
    insertion = np.full((1,len(edge)),1e5,dtype='f')
    keys = rng.integers(0,2**63,size=length,dtype=np.uint64)
    hashes = np.zeros(1,np.uint64)
    for step in range(length):
        if step%16==0 and time.monotonic()>deadline:
            return []
        base = residual-drift
        absolute = abs(base)
        delta = (abs(base+1)-absolute) @ requirements.T
        delta += absolute.sum(1)[:,None]
        delta *= gamma
        delta += option[:,None]
        delta += unused
        normal = ordinary[:,None]+edge[previous[:,None],codes]
        rotated = ordinary[:,None]+insertion[:,codes]
        estimate = np.minimum(normal+1.5,rotated)
        rank = delta+weight*estimate
        if noise:
            rank += noise*rng.random(rank.shape,dtype='f')
        flat = rank.ravel()
        take = min(len(flat),width*3)
        subset = np.argpartition(flat,take-1)[:take]
        subset = subset[flat[subset].argsort()]
        subset = subset[flat[subset]<1e6]
        parent, chosen = divmod(subset,length)
        newhash = hashes[parent]^keys[chosen]
        signature = newhash ^ (keys[chosen]>>np.uint64(1))
        keep = np.sort(np.unique(signature,return_index=True)[1])[:width]
        parent, chosen, hashes = parent[keep],chosen[keep],newhash[keep]
        code = codes[chosen]
        option = delta[parent,chosen]
        next_normal = normal[parent,chosen]
        next_closed = rotated[parent,chosen]
        opening = (closed[parent]-next_normal)[:,None]+edge[penultimate[parent]]+edge[code]
        insertion = np.minimum(insertion[parent],opening)
        ordinary, closed = next_normal, next_closed
        penultimate, previous = previous[parent],code
        residual = base[parent]+requirements[chosen]
        unused = unused[parent]
        unused[np.arange(len(parent)),chosen] = 1e7
        paths = np.column_stack((paths[parent],chosen.astype(np.int32)))
    ranking = (option+closed).argsort()
    return pool[paths[ranking,:]] if not reverse else pool[paths[ranking,::-1]]


def improve(order, blocks):
    upstream = schedule(order,blocks)[0]
    bounds = np.r_[0,np.cumsum(blocks)]
    prefix = np.vstack((np.zeros(spec['options']),increments[order].cumsum(0)))
    dev = abs(prefix).sum(1)*gamma
    width = int(rng.choice([192,384,768,1536]))
    span = int(rng.choice([12,18,24,32,48,64,90]))
    pivot = int(rng.integers(count))
    if rng.random()<.45:
        sums = np.convolve(dev[1:],np.ones(span),'valid')
        pivot = int(np.argmax(sums+rng.normal(0,span**.5*4,len(sums))))+span//2
    low = max(0,min(pivot-span//2,count-span))
    first = bounds.searchsorted(low,side='right')-1
    last = bounds.searchsorted(low+span)
    begin,end = bounds[first],bounds[last]
    left = int(types[upstream[begin-1]]) if begin else -1
    right = int(types[upstream[end]]) if end<count else -1
    left_run = right_run = 0
    while begin>left_run and color[upstream[begin-left_run-1]]==left%spec['colors']:
        left_run += 1
    while end+right_run<count and color[upstream[end+right_run]]==right%spec['colors']:
        right_run += 1
    reverse = rng.random()<.38
    initial = -prefix[end] if reverse else prefix[begin]
    candidates = beam(order[begin:end],initial,width,rng.uniform(.35,1.2),rng.uniform(.01,3.5),reverse)
    local_types = types[upstream[begin:end]]
    original = dev[begin+1:end+1].sum()+edge[local_types[:-1],local_types[1:]].sum()+edge[left,local_types[0]]+edge[local_types[-1],right]
    best = original
    result = None
    for candidate in candidates[:10]:
        charge = gamma*abs(prefix[begin]+increments[candidate].cumsum(0)).sum()
        production, cuts = segment(candidate,left,right,left_run,right_run)
        if production+charge < best-1e-7:
            best = production+charge
            result = candidate,cuts
    if result is not None:
        order[begin:end],blocks[first:last] = result
    return original-best


def solve():
    order = np.arange(count,dtype=np.int64)
    while True:
        rng.shuffle(order)
        _, blocks = segment(order)
        if blocks:
            break
    best = export(order,blocks)
    candidates = beam(np.arange(count),np.zeros(spec['options']),192,.72,.3)
    for candidate in candidates[:6]:
        production,cuts = segment(candidate)
        if cuts and production+gamma*abs(increments[candidate].cumsum(0)).sum()<best:
            order,blocks = candidate.copy(),cuts
            best = export(order,blocks)
    iteration = 0
    checkpoint = time.monotonic()
    while time.monotonic()<deadline:
        improve(order,blocks)
        iteration += 1
        if iteration%30==0:
            _,cuts = segment(order)
            if cuts:
                blocks = cuts
        if time.monotonic()-checkpoint>10:
            best = export(order,blocks)
            checkpoint = time.monotonic()
    export(order,blocks)
    print('windows',iteration,flush=True)


if __name__=='__main__':
    solve()
