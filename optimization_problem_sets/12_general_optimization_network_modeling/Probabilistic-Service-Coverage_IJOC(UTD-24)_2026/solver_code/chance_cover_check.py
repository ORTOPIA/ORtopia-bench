"""Original service covering and chance constraints from sparse binary row indices."""
import math
import numpy as np


def sparse_inputs(d):
    def rows(name,width,count):
        source=d[name]
        if len(source)!=count:raise ValueError('Row count disagreement at '+name)
        out=[]
        for row in source:
            if any(type(i)!=int or not 0<=i<width for i in row) or len(set(row))!=len(row):raise ValueError('Invalid incidence at '+name)
            out.append(tuple(sorted(row)))
        return out
    action_rows=rows('action_indices_by_component',d['n'],d['m'])
    xi=rows('required_components_by_scenario',d['m'],d['s']);p=d['p']
    if len(p)!=len(xi) or len(d['c'])!=d['n'] or any(not math.isfinite(u) or u<0 for u in p) or abs(math.fsum(p)-1)>1e-7:
        raise ValueError('Invalid probability or action cost dimensions')
    weights={};group_id={};lift=np.empty(len(xi),dtype=np.int32)
    for i,(pattern,weight) in enumerate(zip(xi,p)):
        if pattern not in group_id:
            group_id[pattern]=len(group_id);weights[pattern]=[]
        weights[pattern].append(weight);lift[i]=group_id[pattern]
    grouped=list(group_id)
    return action_rows,xi,grouped,np.asarray([math.fsum(weights[k]) for k in grouped]),lift


def check_canonical(data,candidate,tolerance=1e-5):
    try:
        a,xi,groups,p,lift=sparse_inputs(data);v=candidate['variables'];x=np.asarray(v['x'],dtype=float);covered=np.asarray(v['v'],dtype=float)
        if 'z' in v:
            z=np.asarray(v['z'],dtype=float);rows=xi;probs=data['p']
        elif v.get('group_order')=='first_appearance_in_input':
            z=np.asarray(v['z_groups'],dtype=float);rows=groups;probs=p
        else:
            supplied=v['scenario_groups'];z0=np.asarray(v['z_groups'],dtype=float)
            if len(z0)!=len(supplied):raise ValueError('Invalid group decision dimension')
            by_key={}
            for group,val in zip(supplied,z0):
                if 'required_components' in group:k=tuple(sorted(group['required_components']))
                else:k=tuple(i for i,w in enumerate(group['pattern']) if w)
                if k in by_key:raise ValueError('Duplicate scenario group')
                by_key[k]=val
            if set(by_key)!=set(groups):raise ValueError('Missing or additional scenario group')
            z=np.asarray([by_key[k] for k in groups]);rows=groups;probs=p
        if x.shape!=(data['n'],) or covered.shape!=(data['m'],) or z.shape!=(len(rows),):raise ValueError('Decision dimensions differ')
        worst=0.
        for vec in [x,covered,z]:
            if not np.isfinite(vec).all():raise ValueError('Nonfinite decision')
            worst=max(worst,np.max(-vec),np.max(vec-1),np.max(abs(vec-np.rint(vec))))
        for required,cov in zip(a,covered):
            worst=max(worst,cov-sum(x[j] for j in required))
        for ids,y in zip(rows,z):
            if not ids:worst=max(worst,abs(y-1))
            else:worst=max(worst,y-min(covered[i] for i in ids))
        mass=math.fsum(float(v)*float(q) for v,q in zip(z,probs));worst=max(worst,1-data['epsilon']-mass)
        obj=float(x@np.asarray(data['c'],dtype=float));given=candidate.get('objective_value')
        if given is not None:
            if not math.isfinite(given):raise ValueError('Nonfinite objective')
            worst=max(worst,abs(obj-given))
        return dict(passed=bool(worst<=tolerance),max_violation=float(worst),objective_recomputed=obj,probability_mass=mass,
                    original_scenarios=len(xi),distinct_patterns=len(groups),native_binary_variables=len(x)+len(covered)+len(groups),
                    native_rows=len(covered)+sum(map(len,groups))+1)
    except (ValueError,IndexError,KeyError,TypeError) as exc:
        return dict(passed=False,error=str(exc))
