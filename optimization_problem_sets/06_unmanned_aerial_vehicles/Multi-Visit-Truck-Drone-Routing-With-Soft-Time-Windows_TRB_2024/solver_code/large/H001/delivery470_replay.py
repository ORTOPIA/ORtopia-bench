"""Stream all generated source MIP rows against the candidate's exact integer witness."""
from fractions import Fraction
import numpy as np
from delivery470 import counts,evaluate,truck_time


def template(d,a):
    import gurobipy as gp
    from delivery470_source import build_model
    n=d['customers'];m=d['pairs'];nc=list(range(1,n+1));ns=list(range(n+1));ne=list(range(1,n+2))
    arcs=[(i,j) for i in ns for j in ne if i!=j]
    el=list(map(int,a['eligible']))
    # Time and cost inputs are exact integer ticks. One independently sampled
    # scenario is sufficient to compile the coefficient pattern: the only varying
    # numbers are the additive truck travel RHS terms in (16a) and (16b).
    p=dict(n=n,m=m,S=1,N=list(range(n+2)),Nc=nc,Ns=ns,Ne=ne,A=arcs,Nd=el,eligible=set(el),
           M=d['big_m'],B=d['endurance'],W=d['truck_capacity'],Wd=d['drone_capacity'],
           service=a['service'],drone_service=a['flight_service'],launch=d['launch'],retrieval=d['retrieval'],
           drone_travel=a['air'],truck_distance=a['road'],truck_travel={(i,j,0):int(truck_time(a,i,j,0)) for i,j in arcs},
           c=d['truck_cost'],chat=d['flight_cost'],c0=d['deployment_cost'],ce=d['early_cost'],cl=d['late_cost'],
           ck=a['return_cost'],scenario_weight=1,demand=a['demand'],lower=a['opening'],upper=a['closing'],
           depot_end=d['depot_end'],expected_counts=counts(n,m,1,len(el)))
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.start()
        with gp.Model(env=env) as model:
            build_model(model,p)
            A=model.getA().tocsr()
            keys=model.getAttr('VarName');rows=model.getAttr('ConstrName')
            ub=np.array(model.getAttr('UB'));lb=np.array(model.getAttr('LB'))
            obj=np.array(model.getAttr('Obj'),dtype='i8');rhs=np.array(model.getAttr('RHS'),dtype='i8')
            sense=np.asarray(model.getAttr('Sense'));vt=np.asarray(model.getAttr('VType'))
    if np.any(A.data!=np.floor(A.data)):raise ValueError('Non-integer source coefficient')
    A=A.astype('i8');cut=next(i for i,k in enumerate(keys) if k.startswith('omega['))
    r=p['expected_counts']['first_stage_constraints']
    def parse(name):
        category,numbers=name[:-1].split('[')
        return category,tuple(map(int,numbers.split(',')))
    keys=[parse(k) for k in keys]
    varying=[(j,i,h) for j,label in enumerate(rows[r:]) if label.startswith(('16a_','16b_')) for i,h,*_ in [parse(label)[1]]]
    return dict(A=A,keys=keys,rows=rows,rhs=rhs,sense=sense,vt=vt,lb=lb,ub=ub,obj=obj,cut=cut,r=r,p=p,
                varying=tuple(np.asarray(x,dtype='i4') for x in zip(*varying)))


def stats(d,a,t):
    n=d['customers'];m=d['pairs'];s=d['scenarios'];eligible=len(a['eligible']);f=t['cut'];r=t['r'];A=t['A']
    fixed=A[:r,:f];left=A[r:,:f];right=A[r:,f:]
    raw=counts(n,m,s,eligible)
    # Omit source lambda unused after dropping (9), and ineligible z forced to 0
    # by (5a)-(5b); using only source (5b) for these customers drops duplicate
    # (5a) after substitution. Tiny inactive big-M rows are not used to justify
    # the million-variable/million-row admission threshold.
    fcols=f-n*m-(n-eligible)*m
    return dict(variables=fcols+s*right.shape[1],constraints=r-(n-eligible)+s*right.shape[0],
                source_variables=raw['variables'],source_constraints=raw['constraints'],
                source_nonzeros=int(fixed.nnz+s*(left.nnz+right.nnz)),
                genuine_timing_variables= s*(4*n*m+3*n),
                genuine_truck_travel_lower_rows=s*m*(n*n+n),
                explanation='Timing-variable lower count uses customer truck waiting, truck/drone arrival, retrieval readiness, service start, earliness and lateness. Row lower count uses (16b) lower propagation on every non-idle arc with independent scenario travel times.')


def replay(d,a,policy,t=None):
    t=template(d,a) if t is None else t
    A=t['A'];r=t['r'];f=t['cut'];s=d['scenarios']
    coeff0=A[:r,:f];left=A[r:,:f];rec=A[r:,f:]
    cost=0;first=None;early=np.array(t['sense']=='<');late=np.array(t['sense']=='>')
    def feasible(lhs,rhs,low,high):
        delta=lhs-rhs
        if np.any(delta[...,~high]>0) or np.any(delta[...,~low]<0):
            raise ValueError('Original source row violated')
    jr,ii,jj=t['varying'];basetravel=truck_time(a,ii,jj,0)
    lookup=lambda k,st:st.get(k,1 if k[0]=='lambda' else 0)
    for start in range(0,s,32):
        sel=slice(start,min(s,start+32));amount=sel.stop-start
        val,st,rr=evaluate(d,a,policy,sel,True)
        if first is None:
            first=np.array([lookup(k,st) for k in t['keys'][:f]],'i8')
            if np.any(first<t['lb'][:f]) or np.any(first>t['ub'][:f]):raise ValueError('Invalid first stage')
            feasible(coeff0@first,t['rhs'][:r],early[:r],late[:r]);const=left@first-t['rhs'][r:]
        X=np.empty((rec.shape[1],amount),'i8')
        for j,k in enumerate(t['keys'][f:]):X[j]=rr.get(k,0)
        if np.any(X<t['lb'][f:,None]) or np.any(X>t['ub'][f:,None]):raise ValueError('Invalid recourse domain')
        residual=(rec@X).T+const
        residual[:,jr]-=truck_time(a,ii,jj,sel)-basetravel
        feasible(residual,0,early[r:],late[r:])
        obj=int(first@t['obj'][:f])*amount+int(np.sum(t['obj'][f:]@X))
        if val*amount!=obj:raise ArithmeticError('Original objective mismatch')
        cost+=obj
    return Fraction(cost,s),stats(d,a,t)
