import os, sys, time, io, json, base64
from pathlib import Path
start = time.monotonic()
budget = int(os.environ['ORTOPIA_SECONDS_LEFT'])
deadline = start + budget - min(30,budget*.1)
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np
import scipy.sparse as sp
import gurobipy as gp


def report(*args):
    print(round(time.monotonic()-start,2), *args, flush=True)


def main(instance, output):
    spec = json.loads(instance.read_text())
    with np.load(instance.parent/spec['data_file'],allow_pickle=False) as source:
        data = dict(source)
    demand = data['demand'].astype(np.int32)
    weights = data['weights']/data['weights'].sum()
    scenarios, orders = demand.shape
    trains, stations = data['handling'].shape
    confirmed, optional, freight = (spec[key] for key in ('k1','k2','k3'))
    regular = confirmed+optional
    positions = np.arange(stations)[:,None]
    origin,end = data['origin'],data['end']
    stops = ((positions==origin)|(positions==end)).astype(int)
    segments = ((positions[:-1]>=origin)&(positions[:-1]<end)).astype(int)
    gains = data['revenue']+data['penalty']-data['tariff']
    costs = np.r_[data['coach_cost'],data['train_cost']]
    limits = np.repeat([spec['coaches'],1],[optional,freight])
    matrix = sp.vstack([sp.hstack([sp.eye(orders)]*trains),
        sp.block_diag([np.ones((1,orders))]*regular+[segments]*freight),
        sp.kron(sp.eye(trains),stops)],format='csr')
    matrix.eliminate_zeros()
    rhs = np.zeros(matrix.shape[0])
    rhs[-trains*stations:] = data['handling'].ravel()
    rhs[orders:orders+confirmed] = spec['c1']
    first,last = orders+confirmed,len(rhs)-trains*stations

    def capacity(policy):
        coaches = policy[:optional]
        caps = np.where(coaches,coaches*spec['c2'],data['spare'])
        loads = np.repeat(policy[optional:]*spec['c3'],stations-1)
        return np.hstack((caps,np.broadcast_to(loads,(scenarios,len(loads)))))

    incumbent = -np.inf
    def export(policy,shipped):
        nonlocal incumbent
        coaches = policy[:optional].astype(np.int32)
        launch = policy[optional:].astype(np.int32)
        overflow = demand-shipped.sum(axis=1,dtype=np.int32)
        assert np.all(shipped>=0) and np.all(overflow>=0)
        assert np.all((policy>=0)&(policy<=limits))
        assert np.all(shipped@stops.T<=data['handling'])
        assert np.all(shipped[:,:confirmed].sum(2)<=spec['c1'])
        assert np.all(shipped[:,confirmed:regular].sum(2)<=np.where(coaches,coaches*spec['c2'],data['spare']))
        assert np.all(shipped[:,regular:]@segments.T<=launch[:,None]*spec['c3'])
        profits = np.einsum('wki,ki->w',shipped,data['revenue']-data['tariff'])-overflow@data['penalty']
        score = float(weights@profits-costs@policy)
        if score<=incumbent:
            return
        incumbent = score
        stream = io.BytesIO()
        np.savez_compressed(stream,coaches=coaches,reserved=(coaches>0).astype(np.int32),
                            freight=launch,shipped=shipped,overflow=overflow)
        payload = dict(objective=score,npz_base64=base64.b64encode(stream.getvalue()).decode())
        temp = Path(str(output)+'.tmp')
        temp.write_text(json.dumps(payload))
        temp.replace(output)
        report('validated objective',score,policy)

    env = gp.Env(empty=True)
    env.setParam('OutputFlag',0)
    env.start()
    model = gp.Model(env=env)
    model.Params.Threads = 1
    model.Params.Method = 1
    model.Params.Presolve = 0
    variables = model.addMVar(gains.size,obj=gains.ravel())
    model.ModelSense = -1
    rows = model.addMConstr(matrix,variables,'<',rhs)
    model.update()
    varying,capacity_rows = rows[:last],rows[first:last]

    def solve_base(index,caps):
        rhs[:orders] = demand[index]
        rhs[first:last] = caps[index]
        varying.RHS = rhs[:last]
        model.optimize()
        return model.ObjVal

    ranked = np.argsort(demand.sum(1))
    cumulative = weights[ranked].cumsum()
    policy = np.array([3,0,3,0,3,0,0,3,0,3,0,3,0,1,1,1,1,1,1,1])
    search_end = start+min(850,max(0,budget-80)*.8)

    def compare(plans,sample):
        tables = [capacity(plan) for plan in plans]
        values = np.zeros(len(plans))
        for index in sample:
            factor = weights[index] if len(sample)==scenarios else 1/len(sample)
            if time.monotonic()>search_end:
                return None
            values[0] += factor*solve_base(index,tables[0])
            for pos in range(1,len(plans)):
                capacity_rows.RHS = tables[pos][index]
                model.optimize()
                values[pos] += factor*model.ObjVal
        return values-np.array(plans)@costs

    finalists = {}
    baseline = weights@(demand@data['penalty'])
    from itertools import combinations
    for iteration in range(6):
        if time.monotonic()>=search_end:
            break
        plans = [policy]
        for column,limit in enumerate(limits):
            for level in range(limit+1):
                if level!=policy[column]:
                    trial = policy.copy()
                    trial[column] = level
                    plans.append(trial)
        singles = plans[1:]
        for left in singles:
            for right in singles:
                if left.sum()<policy.sum()<right.sum() and not np.any((left!=policy)&(right!=policy)):
                    plans.append(left+right-policy)
        active = np.flatnonzero(policy[:optional]==spec['coaches'])
        idle = np.flatnonzero(policy[:optional]==0)
        for removed in combinations(active,2):
            for added in combinations(idle,2):
                trial = policy.copy()
                trial[list(removed)] = 0
                trial[list(added)] = spec['coaches']
                plans.append(trial)
        for size,retain in ((80,50),(500,12),(scenarios,1)):
            sample = ranked if size==scenarios else ranked[np.searchsorted(cumulative,(np.arange(size)+.5)/size)]
            values = compare(plans,sample)
            if values is None:
                break
            if size==scenarios:
                for plan,value in zip(plans,values):
                    finalists[tuple(plan)] = value-baseline
            order = np.argsort(-values[1:])+1
            report('screened',len(plans),'sample',size,'alternative delta',values[order[0]]-values[0],plans[order[0]])
            plans = [policy]+[plans[idx] for idx in order[:retain]]
        if values is None or values.max()<=values[0]+1e-7:
            break
        policy = plans[1]

    def assign(policy):
        caps = capacity(policy)
        shipped = np.zeros((scenarios,trains,orders),dtype=np.int32)
        pending = []
        upper = -costs@policy-weights@(demand@data['penalty'])
        for index in np.argsort(-weights):
            if time.monotonic()>deadline-2:
                break
            bound = solve_base(index,caps)
            upper += weights[index]*bound
            solution = variables.X
            rounded = np.floor(solution+1e-6).astype(np.int32)
            shipped[index] = rounded.reshape(gains.shape)
            if np.max(np.abs(solution-rounded))>1e-5:
                pending.append((index,bound,variables.RC))
        report('fixed policy LP',upper,'fractional',len(pending))
        export(policy,shipped)
        exact = 0
        for count,(index,bound,reduced) in enumerate(pending):
            if time.monotonic()>=deadline-1:
                break
            rhs[:orders] = demand[index]
            rhs[first:last] = caps[index]
            best = shipped[index].ravel()
            radius = .35
            for attempt in range(4):
                keep = reduced>=-radius-1e-6
                with gp.Model(env=env) as mip:
                    mip.Params.Threads = 1
                    mip.Params.MIPGap = 0
                    mip.Params.TimeLimit = max(.01,min(1.,deadline-time.monotonic()))
                    choice = mip.addMVar(int(keep.sum()),obj=gains.ravel()[keep],vtype='I')
                    mip.ModelSense = -1
                    mip.addMConstr(matrix[:,keep],choice,'<',rhs)
                    choice.Start = best[keep]
                    mip.optimize()
                    if mip.SolCount and mip.ObjVal>gains.ravel()@best:
                        best[:] = 0
                        best[keep] = np.rint(choice.X).astype(np.int32)
                    gap = bound-gains.ravel()@best
                    if (gap<=radius or keep.all()) and mip.Status==gp.GRB.OPTIMAL:
                        exact += int(mip.Status==gp.GRB.OPTIMAL)
                        break
                    radius = max(2*radius,gap+.0001)
            if (count+1)%500==0:
                report('integer assignments',count+1,'certified',exact)
        report('certified fractional cases',exact)
        export(policy,shipped)


    assign(policy)
    for candidate,upper in sorted(finalists.items(),key=lambda pair:-pair[1]):
        if upper<=incumbent or time.monotonic()>=deadline-5:
            break
        if candidate!=tuple(policy):
            assign(np.asarray(candidate))


if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
