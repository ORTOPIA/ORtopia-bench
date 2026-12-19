"""Physical row replay and cost certificate for the two-echelon locker/courier model."""
import math
import numpy as np


def cost_bound(data):
    L=data['lockers'];D=data['delivery_customers'];K=data['pickup_customers'];q=data['demand'];root=data['depot'];sup=data['fleets']['SUP'];loc=data['pickup_at'];assigned=dict(zip(K,D))
    if len(L)<2 or not len(D)==len(K) or len(set(loc.values())-set(L)):return None
    minimums=sorted(sum(q[c] for c in K if loc[c]==l) for l in L)
    if minimums[0]<=0 or sum(minimums[:2])<=sup['capacity'] or any(d not in data['willing'][k] for k,d in assigned.items()):return None
    designated={d:data['compensation'][k][d] for k,d in assigned.items()}
    if any(fee<designated[d] for k,choices in data['compensation'].items() for d,fee in choices.items()):return None
    # Every professional or local delivery has a paid incoming arc of its own.
    # The same shared cost table is often referenced by every fleet in generated data.
    uncovered=set()
    for l,base in [('PF',root),*[(f'LF:{l}',l) for l in L]]:
        costs=data['fleets'][l]['cost'];ident=id(costs)
        if ident not in uncovered:
            if any(costs[i][d]<designated[d] for i in D for d in D if i!=d):return None
            uncovered.add(ident)
        if any(costs[base][d]<designated[d] for d in D):return None
    return math.fsum([sup['cost'][root][l]+sup['cost'][l][root] for l in L]+list(designated.values()))


def names(data):
    L,D,K,o=(data[k] for k in ('lockers','delivery_customers','pickup_customers','depot'))
    for d in D:yield f'zPF[{d}]'
    for l in L:
        for d in D:yield f'zLF[{l},{d}]'
    for l in L:yield f'zSUP[{l}]'
    for k in K:
        for d in data['willing'][k]:yield f'w[{d},{k}]'
    for fleet,b,clients in [('PF',o,D),('SUP',o,L),*[(f'LF:{l}',l,D) for l in L]]:
        nodes=[b]+clients
        for v in ('x','y'):
            for i in nodes:
                for j in nodes:
                    if i!=j:yield f'{v}{fleet}[{i},{j}]'


def check_canonical(data,candidate):
    L,D,K,o=(data[k] for k in ('lockers','delivery_customers','pickup_customers','depot'));q=data['demand'];offers=data['willing'];z=candidate['variables'];worst=0.;count=0;rows=0;cost=0.
    try:
        def read(key,binary=False):
            nonlocal count,worst
            val=z[key];count+=1
            if type(val) not in (float,int) or not math.isfinite(val):raise ValueError('Nonfinite decision '+key)
            worst=max(worst,-val)
            if binary:worst=max(worst,val-1,abs(val-round(val)))
            return val
        def eq(gap):
            nonlocal worst,rows
            worst=max(worst,abs(gap));rows+=1
        pf={d:read(f'zPF[{d}]',True) for d in D};lf={l:{d:read(f'zLF[{l},{d}]',True) for d in D} for l in L};sup={l:read(f'zSUP[{l}]',True) for l in L};served={d:0. for d in D};demand={l:sum(q[d]*lf[l][d] for d in D) for l in L}
        for k in K:
            items={d:read(f'w[{d},{k}]',True) for d in offers[k]};worst=max(worst,sum(items.values())-1);rows+=1
            for d,w in items.items():served[d]+=w;cost+=data['compensation'][k][d]*w
            if data['pickup_at'][k] in demand:demand[data['pickup_at'][k]]+=q[k]+sum(q[d]*w for d,w in items.items())
        for d in D:eq(pf[d]+sum(lf[l][d] for l in L)+served[d]-1)
        for l in L:worst=max(worst,demand[l]-data['locker_capacity'][l]*sup[l]);rows+=1
        jobs=[('PF',o,D,pf,{d:q[d]*pf[d] for d in D}),('SUP',o,L,sup,demand)]+[(f'LF:{l}',l,D,lf[l],{d:q[d]*lf[l][d] for d in D}) for l in L]
        for fleet,base,clients,visit,amount in jobs:
            nodes=[base]+clients;f=data['fleets'][fleet];C=len(nodes);xx=np.zeros((C,C));yy=np.zeros((C,C));cc=np.zeros((C,C))
            for ia,i in enumerate(nodes):
                for jb,j in enumerate(nodes):
                    if i==j:continue
                    xx[ia,jb]=read(f'x{fleet}[{i},{j}]',True);yy[ia,jb]=read(f'y{fleet}[{i},{j}]');cc[ia,jb]=f['cost'][i][j]
            worst=max(worst,float(np.max(yy-f['capacity']*xx)));rows+=C*(C-1);cost+=float(np.sum(xx*cc))
            departures=xx.sum(axis=1);arrivals=xx.sum(axis=0);balance=yy.sum(axis=0)-yy.sum(axis=1)
            for j,client in enumerate(clients,1):eq(departures[j]-visit[client]);eq(arrivals[j]-visit[client]);eq(balance[j]-amount[client]);eq(yy[j,0])
            eq(departures[0]-arrivals[0]);eq(balance[0]+sum(amount.values()))
        if len(z)!=count:raise ValueError('Missing or additional coordinates')
        obj=candidate.get('objective_value')
        if obj is not None:
            if type(obj) not in (int,float) or not math.isfinite(obj):raise ValueError('Nonfinite reported objective')
            worst=max(worst,abs(obj-cost))
        return dict(passed=bool(worst<=1e-5),max_violation=float(worst),objective_recomputed=cost,variables_checked=count,constraints_checked=rows)
    except (KeyError,ValueError,TypeError,IndexError) as exc:return dict(passed=False,error=str(exc))


def check_submission(data,candidate,ctx):
    source=next((s for s in ('decision_values','primal_values','variable_values','variables') if s in candidate),'variables');values=candidate.get(source)
    if not isinstance(values,dict) or ctx['name_map'].get('variables') or not all(k in values for k in names(data)):
        from field_alignment import align_variable_values
        keys=list(names(data));aligned=align_variable_values(ctx,keys,values,source);values=aligned if isinstance(aligned,dict) else dict(zip(keys,aligned,strict=True))
    if 'variables' in candidate and source!='variables' and candidate['variables']!=values:return dict(passed=False,error='Conflicting locker-fleet decision forms')
    result=check_canonical(data,dict(candidate,variables=values))
    if result['passed'] and ctx['export_values']:ctx['exported_values']=values
    return result
