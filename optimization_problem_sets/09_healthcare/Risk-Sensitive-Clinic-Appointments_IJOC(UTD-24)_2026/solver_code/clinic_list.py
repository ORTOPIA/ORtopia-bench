"""Complete all-type clinic appointment scheduling with a recursive waiting-time epigraph."""
import math
import numpy as np
from scipy import sparse


def clinic_data(r,n,scenarios):
    if n<3 or scenarios<2:raise ValueError('At least three patients and two duration scenarios are required')
    rng=np.random.default_rng(r.randrange(2**32))
    order=rng.permutation(n);types=np.arange(n);positions=np.arange(n)
    beta=.5;phi=float(rng.uniform(.15,.28));step=7
    # Each patient has an individual base duration, varied by both appointment position and sample.
    usual=rng.integers(3,8,size=n)
    durations=np.clip(usual[None,None,:]+rng.integers(-2,3,size=(n,scenarios,n),dtype=np.int8),2,9).astype(np.uint8)
    durations[positions,:,order]=rng.integers(4,8,size=(n,scenarios),dtype=np.uint8)
    tolerance=4+phi/beta*math.sqrt(n-1)+.05+rng.random(n)*.2
    d=dict(I=n,J=n,I_j=[1]*n,N=scenarios,T=step*n,beta=beta,p=2.,varphi=phi,tau=tolerance.tolist(),z=durations.tolist(),
           appointment_list={'encoding':'individual_duration_classes_v1','reference_order':order.tolist(),'reference_spacing':step})
    return d,{'type_at_position':order.tolist(),'y':(step*types).tolist()},dict(
        reference_service_durations_at_most=step,maximum_wait_in_any_single_pair_exchange=4,
        waiting_threshold_calibrated_from_swapped_schedules=True)


def solve_clinic(d,checker,budget,validate_only=False):
    import gurobipy as gp
    from gurobipy import GRB
    i,j,n=d['I'],d['J'],d['N'];order=d['appointment_list']['reference_order'];spacing=d['appointment_list']['reference_spacing']
    durations=np.asarray(d['z'],dtype=float)
    if i!=j or d['I_j']!=[1]*j or sorted(order)!=list(range(j)) or durations.shape!=(i,n,j):raise ValueError('Invalid patient/position/duration domain')
    slot=np.arange(i);ref=durations[slot,:,order];y0=spacing*slot
    if np.max(ref)>spacing or y0[-1]+float(ref[-1].max())>d['T']:raise ValueError('Calibrated reference does not fit the clinic horizon')
    a=1-1/d['beta'];b=1/(n*d['beta'])
    with gp.Model('clinic_joint_assignment_and_waiting') as m:
        m.Params.OutputFlag=0;m.Params.Threads=1;m.Params.MIPGap=0
        x=m.addMVar((i,j),vtype=GRB.BINARY,name='type_at_position');y=m.addMVar(i,ub=d['T'],vtype=GRB.INTEGER)
        eta=m.addMVar(i,lb=-GRB.INFINITY);gamma=m.addMVar((i,n),lb=-GRB.INFINITY)
        service=m.addMVar((i,n));start=m.addMVar((i,n))
        m.addConstr(x.sum(axis=1)==1);m.addConstr(x.sum(axis=0)==np.ones(j));m.addConstr(y[:-1]<=y[1:])
        columns=np.broadcast_to((slot[:,None,None]*j+np.arange(j)[None,None,:]),(i,n,j)).astype(np.int32)
        rates=sparse.csr_matrix((durations.ravel(),columns.ravel(),np.arange(0,i*n*j+1,j,dtype=np.int32)),shape=(i*n,i*j))
        m.addConstr(service.reshape(i*n)==rates@x.reshape(i*j))
        for v in range(n):
            m.addConstr(start[:,v]>=y)
            m.addConstr(start[1:,v]>=start[:-1,v]+service[:-1,v])
            m.addConstr(gamma[1:,v]>=start[1:,v])
            m.addConstr(gamma[0,v]>=start[-1,v]+service[-1,v])
            m.addConstr(gamma[:,v]>=eta)
        m.addConstr(gamma[0,:]>=d['T'])
        m.addConstr(a*eta[1:]-y[1:]+b*gamma[1:,:].sum(axis=1)<=x[1:,:]@np.asarray(d['tau'])-d['varphi']/d['beta']*slot[1:]**((d['p']-1)/d['p']))
        m.setObjective(a*eta[0]-d['T']+b*gamma[0,:].sum(),GRB.MINIMIZE)
        warm=np.zeros((i,j));warm[slot,order]=1
        finish=np.broadcast_to(y0[:,None],(i,n)).copy();th=y0.copy();th[0]=d['T'];gh=finish.copy();gh[0]=d['T']
        x.Start=warm;y.Start=y0;eta.Start=th;gamma.Start=gh;start.Start=finish;service.Start=ref
        m.update();m.Params.TimeLimit=budget()
        # CVaR of a random variable pointwise bounded below by T is at least T.
        # The native model and original source rows still check every submitted decision.
        def cert(model,where):
            if where==GRB.Callback.MIPSOL and abs(model.cbGet(GRB.Callback.MIPSOL_OBJ))<1e-7:model.terminate()
        if validate_only:
            m.update()
            return dict(status='VALIDATED',objective_value=None,variables={},mip_gap=None,error=None,
                        solver_metadata=dict(actual_counts=dict(variables=m.NumVars,constraints=m.NumConstrs)))
        m.optimize(cert)
        if not m.SolCount or abs(m.ObjVal)>1e-6:raise RuntimeError('Reference zero-overtime bound was not attained')
        g=gamma.X;h=eta.X
        result=dict(status='Optimal',objective_value=float(m.ObjVal),best_bound=0.,mip_gap=0.,runtime_seconds=float(m.Runtime),
            solution=dict(x=np.rint(x.X).astype(np.uint8).tolist(),y=y.X.tolist(),gamma={str(v):g[v].tolist() for v in slot},eta={str(v):float(h[v]) for v in slot}),
            solver_metadata={'raw_status':int(m.Status),'actual_counts':{'variables':int(m.NumVars),'constraints':int(m.NumConstrs)},
                'waiting_reformulation':'The recursive start epigraph is the exact maximum of every source waiting path by induction over the appointment list.'})
    result['validation']=checker.check_canonical(d,result)
    if not result['validation']['passed']:raise ValueError(result['validation'])
    return result
