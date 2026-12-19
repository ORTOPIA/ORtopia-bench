"""Independent scalar-equation replay for the appointment scheduling formulation."""
import math
import numpy as np


def check_canonical(d, candidate, tolerance=1e-5):
    try:
        I,J,N=d['I'],d['J'],d['N']
        sol=candidate['solution']
        x=np.asarray(sol['x'],dtype=float);y=np.asarray(sol['y'],dtype=float)
        if set(sol['eta']) != {str(i) for i in range(I)} or set(sol['gamma']) != {str(i) for i in range(I)}:
            raise ValueError('Threshold or scenario index sets disagree with the instance')
        eta=np.asarray([sol['eta'][str(i)] for i in range(I)]);gam=np.asarray([sol['gamma'][str(i)] for i in range(I)])
        if x.shape!=(I,J) or y.shape!=(I,) or gam.shape!=(I,N) or eta.shape!=(I,):
            raise ValueError('Unexpected candidate dimensions')
        if any(not np.isfinite(v).all() for v in (x,y,eta,gam)):
            raise ValueError('Nonfinite candidate')
        worst=max(0.,np.max(abs(x.sum(axis=1)-1)),np.max(abs(x.sum(axis=0)-d['I_j'])),np.max(abs(x-np.rint(x))),np.max(-x),np.max(x-1),np.max(abs(y-np.rint(y))),np.max(-y),np.max(y-d['T']),np.max(y[:-1]-y[1:]),np.max(eta[:,None]-gam),np.max(d['T']-gam[0]))
        z=np.asarray(d['z']);durations=np.einsum('inj,ij->in',z,x);beta=d['beta'];a=1-1/beta;b=1/(N*beta)
        for i in range(I):
            end=i if i else I
            if i:
                worst=max(worst,np.max(y[i]-gam[i]),a*eta[i]-y[i]+b*np.sum(gam[i])-x[i]@d['tau']+(d['varphi']/beta)*i**((d['p']-1)/d['p']))
            total=np.zeros(N)
            for t in reversed(range(end)):
                total+=durations[t]
                worst=max(worst,np.max(y[t]+total-gam[i]))
        obj=float(a*eta[0]-d['T']+b*np.sum(gam[0]))
        if candidate.get('objective_value') is not None:
            expected=float(candidate['objective_value'])
            if not math.isfinite(expected):raise ValueError('Nonfinite objective')
            worst=max(worst,abs(obj-expected))
        nc=I*(J+2+N)
        nr=(I-1)+N*sum(range(1,I))+N*(I-1)+I*N+N+N*I+I+J+(I-1)+1
        return dict(passed=bool(worst<=tolerance),max_violation=float(worst),objective_recomputed=obj,variables_checked=nc,constraints_checked=nr)
    except (TypeError,ValueError,KeyError,IndexError) as exc:
        return dict(passed=False,error=str(exc))


def coordinates(d):
    for i in range(d['I']):
        for j in range(d['J']):yield f'x_{i+1}_{j+1}'
    for i in range(d['I']):yield f'y_{i+1}'
    for i in range(d['I']):yield f'eta_{i}'
    for i in range(d['I']):
        for n in range(d['N']):yield f'gamma_{i}_{n+1}'


def check_submission(d,candidate,ctx):
    from field_alignment import align_variable_values
    I,J,N=d['I'],d['J'],d['N'];named=next((k for k in ('decision_values','primal_values','variable_values','variables') if k in candidate),None)
    nested=candidate.get('solution')
    if named is not None and isinstance(candidate[named],dict) and set(candidate[named])=={'x','y','eta','gamma'}:
        if nested is not None and nested!=candidate[named]:return dict(passed=False,error='Conflicting appointment decision representations')
        nested=candidate[named];named=None
    if named is None:
        report=check_canonical(d,dict(candidate,solution=nested))
        if report['passed'] and ctx['export_values']:
            s=nested;values=(v for block in ([v for row in s['x'] for v in row],s['y'],[s['eta'][str(i)] for i in range(I)],*(s['gamma'][str(i)] for i in range(I))) for v in block)
            ctx['exported_values']=dict(zip(coordinates(d),values,strict=True))
        return report
    names=list(coordinates(d));values=candidate[named]
    if isinstance(values,dict) and not ctx['name_map'].get('variables') and len(values)==len(names) and all(k in values for k in names):aligned=values
    else:aligned=align_variable_values(ctx,names,values,named)
    ordered=iter((aligned[k] for k in names) if isinstance(aligned,dict) else aligned)
    solution=dict(x=[[next(ordered) for j in range(J)] for i in range(I)],y=[next(ordered) for i in range(I)],eta={str(i):next(ordered) for i in range(I)},gamma={str(i):[next(ordered) for n in range(N)] for i in range(I)})
    if 'solution' in candidate and solution!=candidate['solution']:return dict(passed=False,error='Conflicting appointment decision representations')
    report=check_canonical(d,dict(candidate,solution=solution))
    if report['passed'] and ctx['export_values']:ctx['exported_values']=aligned if isinstance(aligned,dict) else dict(zip(names,aligned,strict=True))
    return report
