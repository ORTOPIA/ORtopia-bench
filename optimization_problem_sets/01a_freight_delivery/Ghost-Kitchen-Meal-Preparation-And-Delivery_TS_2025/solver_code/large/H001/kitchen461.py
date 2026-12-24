"""Nonanticipative integrated cook and courier schedules on a finite arrival tree."""
import numpy as np


def geometry(a, i, j):
    return np.abs(a['xy'][i]-a['xy'][j]).sum(axis=-1)+a['street'][i]+2


def histories(d):
    n=2**(d['depth']+1)-1; base=d['base_orders']; paths=[]; orders=[]
    for node in range(n):
        par=(node-1)//2
        paths.append((paths[par] if node else [])+[node])
        orders.append((orders[par]+[base+node-1]) if node else list(range(base)))
    return paths,orders


def verify(d,a,sol):
    paths,orders=histories(d);n=len(paths);leaf0=n//2; costs=[];total_pairs=0
    if any(not np.all(np.isfinite(sol[key])&(sol[key]==np.round(sol[key]))) for key in ('prep','dispatch')):
        return dict(passed=False,objective=0)
    def decode(key):
        records=[[] for _ in paths]
        for rec in np.asarray(sol[key],int):
            k,t=rec[:2];ix=rec[2:];ids=ix if key=='prep' or ix[-1]!=-1 else ix[:1]
            if k<0 or k>=n or len(set(ids))!=len(ids) or any(i not in orders[k] for i in ids):raise ValueError
            depth=len(paths[k])-1;end=d['horizon']+1 if k>=leaf0 else a['epoch'][depth+1]
            if not a['epoch'][depth]<=t<end or any(t*8<=a['release'][i] for i in ids):raise ValueError
            records[k].append(tuple(rec[1:]))
        return records
    try:
        starts=decode('prep');sends=decode('dispatch')
        for leaf in range(leaf0,n):
            clocks={};loads=np.zeros((len(a['cooks']),d['horizon']+1),int);visits={};courier=[];cost=0
            for k in paths[leaf]:
                for t,i in starts[k]:
                    if i in clocks:raise ValueError
                    clocks[i]=t+a['prep'][i];loads[a['food'][i],t:clocks[i]]+=1
                for t,i,j in sends[k]:
                    route=[i,j] if j>=0 else [i];total_pairs+=j>=0
                    elapsed=int(a['outward'][i])
                    for q,order in enumerate(route):
                        if q:elapsed+=int(geometry(a,i,order))
                        if order in visits:raise ValueError
                        visits[order]=(t,t*8+elapsed)
                        cost+=max(0,t*8+elapsed-a['outward'][i]-a['release'][order]-d['promise_ticks'])
                    finish=t*8+elapsed+a['inward'][route[-1]]
                    if finish>8*d['horizon']:raise ValueError
                    courier.extend([(8*t,1),(finish,-1)])
            if set(clocks)!=set(orders[leaf]) or set(visits)!=set(clocks) or np.any(loads>a['cooks'][:,None]):raise ValueError
            if any(clocks[i]>dep or arr-8*clocks[i]>a['freshness'][a['food'][i]] for i,(dep,arr) in visits.items()):raise ValueError
            used=0
            for _,change in sorted(courier):
                used+=change
                if used>d['vehicles']:raise ValueError
            costs.append(cost)
    except (IndexError,TypeError,ValueError):
        return dict(passed=False,objective=0)
    numerator=sum(int(q)*int(m) for q,m in zip(costs,a['leaf_mass']));denominator=8*int(sum(a['leaf_mass']))
    return dict(passed=True,objective=numerator/denominator,objective_numerator=numerator,objective_denominator=denominator,
                realized_bundled_trips=int(total_pairs),checked_histories=len(costs))
