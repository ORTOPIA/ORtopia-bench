import os
import time
import json
import sys
import io
import base64
from pathlib import Path

start = time.monotonic()
seconds = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = start + seconds - min(80, max(4, seconds * .08))
for variable in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[variable] = '1'
import numpy as np
from scipy.optimize import minimize, Bounds

source, destination = map(Path, sys.argv[1:])
config = json.loads(source.read_text())
with np.load(source.parent / config['data_file'], allow_pickle=False) as archive:
    data = dict(archive)
tail, head, terminal, kind = (data[key] for key in ('f','t','terminal','kind'))
size = len(kind)
inside = np.flatnonzero(kind == 0)
res = data['is_res'].astype(bool)
coef = np.where(res, 1., data['c1'])
scale = 1. / (data['loss'] * (1. + res.astype(float)))
lower, upper = data['pmin'], data['pmax']
qlo, qhi = data['qmin'], data['qmax']
cap = data['capacity']
wp, wq = data['wp'], data['wq']
price, effort = data['injection_price'], data['flow_price']
targetp, targetq = data['target_p'], data['target_q']
nomination_dual = np.zeros_like(targetq)
arc_dual = np.zeros_like(cap)
edges = np.arange(len(tail), dtype=np.int32)
nodes = np.concatenate([tail, head])
order = np.argsort(nodes, kind='stable')
degree = np.bincount(nodes)
offset = degree.cumsum() - degree
adj = np.full((size, degree.max()), -1, dtype=np.int32)
adj[nodes[order], np.arange(len(nodes)) - np.repeat(offset, degree)] = order % len(edges)
assert not np.any((kind[tail]==0) & (kind[head]==0))

def balance(flow):
    return np.bincount(tail,flow,size) - np.bincount(head,flow,size)

def roots(pressure, ids, goal, smooth, steps):
    arcs = adj[ids]
    forward = tail[arcs] == ids[:,None]
    neighbor = pressure[np.where(forward, head[arcs], tail[arcs])]
    first = np.where(forward, coef[arcs], 1.)
    second = np.where(forward, 1., coef[arcs]) * neighbor**2
    factor = scale[arcs] * (arcs >= 0)
    resistor = res[arcs]
    left, right = lower[ids].copy(), upper[ids].copy()
    for iteration in range(steps):
        mid = (left+right)*.5
        diff = mid[:,None]-neighbor
        value = (first*mid[:,None]**2-second+resistor*diff*abs(diff))*factor
        if smooth:
            flow = value / np.sqrt(np.sqrt(value**2+smooth**4))
        else:
            flow = np.copysign(np.sqrt(abs(value)),value)
        small = flow.sum(axis=1) < goal
        left = np.where(small, mid, left)
        right = np.where(small, right, mid)
    return (left+right)*.5

def exact(pressure):
    first, second = pressure[tail], pressure[head]
    diff = first-second
    value = scale*(coef*first**2-second**2+res*diff*abs(diff))
    return np.copysign(np.sqrt(abs(value)),value)

def score(pressure, injection, flow):
    return float(wp @ (pressure-targetp)**2 + wq @ (injection-targetq)**2 + price @ injection + effort @ flow**2)

def evaluate(values, smooth, penalty):
    if time.monotonic() > deadline-5:
        raise TimeoutError
    pressure = np.empty(size)
    pressure[terminal] = values
    pressure[inside] = roots(pressure,inside,0.,smooth,31)
    first, second = pressure[tail], pressure[head]
    diff = first-second
    correction = res*abs(diff)
    value = scale*(coef*first**2-second**2+diff*correction)
    square = value**2+smooth**4
    inv = 1./np.sqrt(np.sqrt(square))
    flow = value*inv
    sensitivity = scale*inv*(1.+smooth**4/square)
    forward = sensitivity*(first*coef+correction)
    backward = sensitivity*(second+correction)
    net = balance(flow)
    injection = net[terminal]
    shifted = injection + nomination_dual/(2*penalty)
    margin = min(.002, smooth*.12)
    violation = shifted-np.clip(shifted,qlo+margin,qhi-margin)
    shifted_flow = flow + arc_dual/(2*penalty)
    excess = shifted_flow-np.clip(shifted_flow,-cap+margin,cap-margin)
    residual = net[inside]
    total = score(pressure,injection,flow)+penalty*(violation@violation+excess@excess+residual@residual)
    dual = np.empty(size)
    dual[terminal] = 2*wq*(injection-targetq)+price+2*penalty*violation
    dual[inside] = 2*penalty*residual
    cost = dual[tail]-dual[head]+2*effort*flow+2*penalty*excess
    grad = 2*wp*(pressure-targetp)+np.bincount(tail,forward*cost,size)-np.bincount(head,backward*cost,size)
    arcs = adj[inside]
    outgoing = tail[arcs]==inside[:,None]
    own = np.where(outgoing,forward[arcs],backward[arcs])*(arcs>=0)
    other = np.where(outgoing,backward[arcs],forward[arcs])*(arcs>=0)
    free = (pressure[inside]>lower[inside]+1e-9)&(pressure[inside]<upper[inside]-1e-9)
    multiplier = grad[inside]*free/own.sum(axis=1)
    np.add.at(grad,np.where(outgoing,head[arcs],tail[arcs]),multiplier[:,None]*other)
    return total, grad[terminal]

baseline = 1.+.04*kind
best = np.inf

def save(pressure,net,flow):
    global best
    injection = net[terminal]
    objective = score(pressure,injection,flow)
    if not objective < best:
        return
    assert np.all((pressure>=lower)&(pressure<=upper))
    assert np.all((injection>=qlo)&(injection<=qhi))
    assert np.all(abs(flow)<=cap) and max(abs(net[inside]))<1e-7
    diff = pressure[tail]-pressure[head]
    loss = data['loss']*abs(flow)*flow
    error = coef*pressure[tail]**2-pressure[head]**2+res*diff*abs(diff)-np.where(res,2*loss,loss)
    assert np.max(abs(error))<1e-10
    buf = io.BytesIO()
    np.savez_compressed(buf,pressure=pressure,injection=injection,flow=flow)
    temp = destination.with_suffix('.tmp')
    temp.write_text(json.dumps(dict(objective=objective,npz_base64=base64.b64encode(buf.getvalue()).decode())))
    temp.replace(destination)
    best = objective
    print('Incumbent',best,'internal error',abs(net[inside]).max(),'elapsed',time.monotonic()-start,flush=True)

def restore(values):
    pressure = baseline.copy()
    pressure[terminal] = values
    for iteration in range(80):
        if np.isfinite(best) and time.monotonic()>deadline:
            return
        pressure[inside] = roots(pressure,inside,0.,0.,54)
        flow = exact(pressure)
        net = balance(flow)
        bad = np.flatnonzero((net[terminal]<qlo)|(net[terminal]>qhi))
        blocked = inside[abs(net[inside])>5e-8]
        overloaded = np.flatnonzero(abs(flow)>cap)
        if not (bad.size+blocked.size+overloaded.size):
            save(pressure,net,flow)
            return
        if iteration in (0,10,30):
            print('Restoring',iteration,len(bad),len(blocked),len(overloaded),flush=True)
        if len(bad):
            ids = terminal[bad]
            goal = np.clip(net[ids],qlo[bad]+.008,qhi[bad]-.008)
            pressure[ids] = roots(pressure,ids,goal,0.,32)
        if len(blocked) and iteration<7:
            arcs = adj[blocked]
            outgoing = tail[arcs]==blocked[:,None]
            neighbors = np.where(outgoing,head[arcs],tail[arcs])
            weights = (arcs>=0)*scale[arcs]*(np.where(outgoing,1.,coef[arcs])*pressure[neighbors]+res[arcs]*abs(pressure[blocked,None]-pressure[neighbors]))/np.maximum(.035,abs(flow[arcs]))
            steps = 1.03*net[blocked]/(weights**2).sum(axis=1)
            np.add.at(pressure,neighbors,steps[:,None]*weights)
            np.clip(pressure,lower,upper,out=pressure)
        elif len(blocked):
            arcs = adj[blocked].ravel()
            arcs = arcs[arcs>=0]
            ids = np.unique(np.r_[tail[arcs],head[arcs]])
            pressure[ids] += .075*(baseline[ids]-pressure[ids])
        if len(overloaded):
            ids = np.unique(np.r_[tail[overloaded],head[overloaded]])
            pressure[ids] += .045*(baseline[ids]-pressure[ids])
        if iteration>=8 and len(bad):
            arcs = adj[terminal[bad]].ravel()
            arcs = arcs[arcs>=0]
            ids = np.unique(np.r_[tail[arcs],head[arcs]])
            pressure[ids] += .15*(baseline[ids]-pressure[ids])

values = baseline[terminal]
restore(values)

def conditioning(values,smooth):
    pressure = baseline.copy()
    pressure[terminal] = values
    pressure[inside] = roots(pressure,inside,0.,smooth,35)
    flow = exact(pressure)
    square = flow**4+smooth**4
    slope = scale*(1.+smooth**4/square)/square**.25
    total = np.bincount(tail,slope,size)+np.bincount(head,slope,size)
    curvature = total[terminal]*np.sqrt(wq+.08+penalty*(nomination_dual!=0))
    return np.clip(35./curvature,.003,3.)

def scaled_eval(displacement):
    objective, gradient = evaluate(np.clip(values+units*displacement,low,high),smooth,penalty)
    return objective, gradient*units

low, high = lower[terminal], upper[terminal]
stages = [(.25,1.,90),(.12,2.,140),(.08,3.,240),(.055,4.,320),(.04,5.,400),(.028,6.,460),(.02,8.,500),(.014,10.,550),(.009,12.,600),(.006,16.,700),(.004,20.,750),(.0025,25.,800)]
stages.extend([(.0018,25.,450),(.0012,25.,500),(.0008,25.,550),(.0005,25.,600)])
for smooth, penalty, limit in stages:
    if time.monotonic()>deadline-6:
        break
    units = conditioning(values,smooth)
    bounds = Bounds((low-values)/units,(high-values)/units)
    latest = [None]
    def record(current):
        latest[0] = current.copy()
    try:
        result = minimize(scaled_eval,np.zeros_like(values),jac=True,method='L-BFGS-B',bounds=bounds,callback=record,
                          options=dict(maxiter=limit,maxcor=12,ftol=2e-12,maxls=30))
    except TimeoutError:
        if latest[0] is not None:
            restore(np.clip(values+units*latest[0],low,high))
        break
    values = np.clip(values+units*result.x,low,high)
    print('Stage',smooth,result.nit,result.fun,flush=True)
    restore(values)
    if smooth<=.08 and time.monotonic()<deadline:
        pressure = baseline.copy()
        pressure[terminal] = values
        pressure[inside] = roots(pressure,inside,0.,smooth,43)
        raw = exact(pressure)
        flow = raw*abs(raw)/np.sqrt(np.sqrt(raw**4+smooth**4))
        margin = min(.002,smooth*.12)
        shifted = balance(flow)[terminal]+nomination_dual/(2*penalty)
        nomination_dual[:] = 2*penalty*(shifted-np.clip(shifted,qlo+margin,qhi-margin))
        shifted_flow = flow+arc_dual/(2*penalty)
        arc_dual[:] = 2*penalty*(shifted_flow-np.clip(shifted_flow,-cap+margin,cap-margin))
assert np.isfinite(best)
