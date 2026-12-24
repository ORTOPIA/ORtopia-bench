import os
import time
started = time.monotonic()
budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = started + min(780, max(0, budget - 55))
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import json
import random
import sys
from pathlib import Path
import numpy as np

source, output = map(Path, sys.argv[1:])
spec = json.loads(source.read_text())
with np.load(source.parent / spec['data_file'], allow_pickle=False) as data:
    options, processing, jobs = [data[key].tolist() for key in ('options','processing','job')]
count = len(jobs)
resources = range(spec['resource_count'])
rng = random.Random(2941)
prices = [0]*16 + [63,54,70]
modes = []
for row, times in zip(options, processing):
    available = []
    for left, col in enumerate((0,1,4)):
        for right, other in enumerate((2,3,4)):
            first, second = row[col], row[other]
            if first != second:
                duration = max(times[col], times[other])
                cost = duration*(126+prices[first]+prices[second])
                available.append((cost, first, second, duration, left, right))
    modes.append(sorted(available))
bound = sum(group[0][0] for group in modes)/(9*126+sum(prices))
print('capacity lower bound',bound,flush=True)
best = float('inf')

def export(schedule):
    global best
    makespan = max(start+mode[3] for start,mode in schedule)
    if makespan >= best:
        return
    free = [0]*len(resources)
    ends = {}
    for index in sorted(range(count),key=lambda index:schedule[index][0]):
        start, (_, first, second, duration, left, right) = schedule[index]
        columns = ((0,1,4)[left], (2,3,4)[right])
        assert first != second and tuple(options[index][col] for col in columns)==(first,second)
        assert duration == max(processing[index][col] for col in columns)
        assert start >= max(free[first],free[second])
        free[first] = free[second] = start+duration
    for index,(start,mode) in enumerate(schedule):
        assert start >= ends.get(jobs[index],0)
        ends[jobs[index]] = start+mode[3]
    decisions = dict(choice=[mode[4:] for start,mode in schedule],start=[float(start) for start,mode in schedule],duration=[float(mode[3]) for start,mode in schedule],makespan=float(makespan))
    temp = output.with_suffix('.partial')
    temp.write_text(json.dumps(dict(decisions=decisions,objective=makespan)))
    temp.replace(output)
    best = makespan
    print('incumbent',best,'elapsed',round(time.monotonic()-started,2),flush=True)

def allocate():
    chosen = [rng.choice([mode for mode in group if mode[0]==group[0][0]]) for group in modes]
    loads = [0]*19
    for _,first,second,duration,*rest in chosen:
        loads[first] += duration
        loads[second] += duration
    order = list(range(count))
    def penalty(machine, load):
        if machine >= 16:
            return abs(load-1234)*60 + max(0,load-1234)**2*10
        return (load-1157)**2*0.025 + max(0,load-1192)**2*0.5
    for sweep in range(10):
        rng.shuffle(order)
        for index in order:
            _,first,second,duration,*rest = chosen[index]
            loads[first] -= duration
            loads[second] -= duration
            low = float('inf')
            for mode in modes[index]:
                cost,first,second,duration,left,right = mode
                if sweep<4 and cost>modes[index][0][0]: break
                value = (cost-modes[index][0][0])*0.32 + rng.random()*max(0.01,6-sweep)
                for machine in (first,second):
                    value += penalty(machine,loads[machine]+duration)-penalty(machine,loads[machine])
                if value < low:
                    low,chosen[index] = value,mode
            _,first,second,duration,*rest = chosen[index]
            loads[first] += duration
            loads[second] += duration
    return chosen,loads

def polish(plan, step, size):
    import gurobipy as gp
    selected = sorted(range(count), key=lambda index:plan[index][0])[-size:]
    tail = set(selected)
    release = [0]*19
    ready = [0]*count
    for index,(start,mode) in enumerate(plan):
        if index in tail:
            continue
        finish = start+mode[3]
        for machine in mode[1:3]:
            release[machine] = max(release[machine],finish)
        successor = index+step
        if successor in tail and jobs[successor]==jobs[index]:
            ready[successor] = finish
    limit = best-1
    if max(release)>limit:
        return
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0)
        env.start()
        with gp.Model(env=env) as model:
            model.Params.Threads = 2
            model.Params.TimeLimit = max(.1,min(6,deadline-time.monotonic()))
            model.Params.MIPFocus = 1
            intervals = {}
            values = {}
            starts = {}
            ends = {}
            for index in selected:
                values[index] = []
                current = plan[index][1]
                alternatives = [current]+[mode for mode in modes[index] if mode!=current and mode[3]<=current[3]+3]
                for mode in alternatives[:max(1,2600//(size*size))]:
                    _,first,second,duration,*rest = mode
                    earliest = max(ready[index],release[first],release[second])
                    for start in range(earliest,limit-duration+1):
                        active = model.addVar(vtype='B')
                        values[index].append((active,start,mode))
                        for machine in (first,second):
                            for slot in range(start,start+duration):
                                intervals.setdefault((machine,slot),[]).append(active)
                if not values[index]:
                    return
                model.addConstr(gp.quicksum(active for active,start,mode in values[index])==1)
                starts[index] = gp.quicksum(active*start for active,start,mode in values[index])
                ends[index] = gp.quicksum(active*(start+mode[3]) for active,start,mode in values[index])
                previous = index-step
                if previous in tail and jobs[previous]==jobs[index]:
                    model.addConstr(starts[index]>=ends[previous])
            for overlap in intervals.values():
                if len(overlap)>1:
                    model.addConstr(gp.quicksum(overlap)<=1)
            for slot in range(min(release),limit):
                occupied = [active for machine in resources for active in intervals.get((machine,slot),())]
                if occupied:
                    model.addConstr(gp.quicksum(occupied)<=2*(sum(value<=slot for value in release)//2))
            model.update()
            if max(model.NumVars,model.NumConstrs)>1999:
                return
            model.optimize()
            if model.SolCount:
                for index in selected:
                    plan[index] = next((start,mode) for active,start,mode in values[index] if active.X>.5)
                publish(plan,step)

def publish(plan,step):
    horizon = max(start+mode[3] for start,mode in plan)
    export(plan if step==1 else [(horizon-start-mode[3],mode) for start,mode in plan])

def search(width,reverse):
    length_weight = (.055,.055,.055,.42,.19,.34)[iteration%6]
    chosen,loads = allocate()
    work = sum(loads)//2
    print('assignment',work/9,loads,flush=True)
    incident = [0]*19
    masks, successors, depths = [],[],[]
    ready = 0
    step = -1 if reverse else 1
    for index,(_,first,second,duration,left,right) in enumerate(chosen):
        bit = 1<<index
        incident[first] |= bit
        incident[second] |= bit
        masks.append((1<<first)|(1<<second))
        if not (0<=index-step<count and jobs[index-step]==jobs[index]): ready |= bit
        depth = 0
        while 0<=index+(depth+1)*step<count and jobs[index+(depth+1)*step]==jobs[index]: depth += 1
        successors.append(1<<(index+step) if depth else 0)
        depths.append(depth)
    blocked = [incident[mode[1]]|incident[mode[2]] for mode in chosen]
    beam = [(0,ready,(),loads,0,0,None)]
    target = work/9
    for level in range(count):
        if level%50==0 and best<float('inf') and time.monotonic()>deadline: return
        remaining = count-level
        limit = width if remaining>350 else width*3 if remaining>100 else width*18
        pool = []
        seen = set()
        for now,waiting,running,projected,waste,progress,path in beam:
            free = (1<<19)-1
            eligible = waiting
            for finish,task in running:
                free ^= masks[task]
                eligible &= ~blocked[task]
            while not eligible:
                advance = running[0][0]
                delay = advance-now
                waste += delay*((free.bit_count()-1)//2)
                projected = [value+delay if free>>machine&1 else value for machine,value in enumerate(projected)]
                now = advance
                while running and running[0][0]==now:
                    task = running[0][1]
                    running = running[1:]
                    free |= masks[task]
                    waiting |= successors[task]
                eligible = waiting
                for finish,task in running:
                    eligible &= ~blocked[task]
            estimate = target+waste/9
            slack = max(0,estimate-now)
            overload = sum(max(0,value-estimate-0.5)**2 for value in projected)
            base = waste + .42*overload + 3*max(0,max(projected)-estimate-.5)
            finishes = [finish for finish,task in running]
            candidates = []
            while eligible:
                bit = eligible & -eligible
                eligible ^= bit
                index = bit.bit_length()-1
                _,first,second,duration,left,right = chosen[index]
                finish = now+duration
                urgency = (projected[first]+projected[second]-2*estimate)/max(12,slack*.07)
                priority = urgency + 1.25*depths[index] + .9*finishes.count(finish) + length_weight*duration + rng.random()*2.2
                candidates.append((priority,index))
            if len(candidates)>5:
                candidates.sort(reverse=True)
                candidates = candidates[:5]
            for priority,index in candidates:
                finish = now+chosen[index][3]
                active = tuple(sorted(running+((finish,index),)))
                pending = waiting^(1<<index)
                key = (active,pending)
                if key in seen: continue
                seen.add(key)
                gain = progress+depths[index]
                score = base - .35*priority - .35*gain + rng.random()*.8
                if remaining>1:
                    next_time = active[0][0] if len(active)==9 else now
                    available = pending
                    idle = free ^ masks[index]
                    exclusions = 0
                    for release,task in active:
                        if release==next_time:
                            available |= successors[task]
                            idle |= masks[task]
                        else:
                            exclusions |= blocked[task]
                    if not available & ~exclusions:
                        delay = next((release-next_time for release,task in active if release>next_time),1)
                        score += delay*((idle.bit_count()-1)//2 + 1.5*(idle>>16).bit_count())
                    score += 1.1*(next_time-now)*((free^masks[index])>>16).bit_count()
                if remaining==1: score = active[-1][0]
                pool.append((score,(now,pending,active,projected,waste,gain,(path,index,now))))
        pool.sort(key=lambda item:item[0])
        beam = [state for score,state in pool[:limit]]
    now,waiting,running,projected,waste,progress,path = beam[0]
    horizon = running[-1][0]
    schedule = [None]*count
    while path:
        path,index,start = path
        schedule[index] = (start,chosen[index])
    publish(schedule,step)
    if horizon<=best+5:
        for size in (12,18,24,30,36,44):
            if time.monotonic()>=deadline or best<=bound+1:
                break
            polish(schedule,step,size)

for iteration in range(80):
    search([1,6,15,14,18,24][min(iteration,5)],iteration%2)
    if time.monotonic()>=deadline or best<=bound+1: break
