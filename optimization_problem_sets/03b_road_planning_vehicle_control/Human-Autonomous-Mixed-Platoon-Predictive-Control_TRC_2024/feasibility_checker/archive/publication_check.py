"""Independently check a submitted solution against a public instance."""
from pathlib import Path
import json
from verify_solution import verify


def check_controls(data,sol,raw):
    # Control-only replay. Propagate the submitted accelerations exactly as
    # rationals. Floating state displays use the existing GP comparison
    # tolerance and never substitute for the propagated trajectory.
    import hashlib,math
    import numpy as np
    from verify_solution import q,vector,root_upper,F,NormalDist
    assert sol['instance_id']==data['instance_id'] and sol['input_sha256']==hashlib.sha256(raw).hexdigest()
    assert sol['formulation']==data['formulation']
    n,m,k,h=data['N'],data['N_a'],data['k'],q(data['T'])
    assert len(sol['stages'])==n+1 and len(sol['posterior'])==n and n==sol['horizon'] and m==sol['fleet']
    A,B,R=map(q,[data['weights'][k] for k in ('Q_1','Q_2','R')])
    target=vector(data['v_ref'][:n])
    if 'active_v_ref' in data:assert vector(data['active_v_ref'])==target
    lo,hi,al,ah=[q(data['bounds'][key]) for key in ('v_min','v_max','acc_min','acc_max')]
    safety=q(data['safety']['Delta']);prob=q(data['safety']['p_def']);assert 0<prob<1
    z=NormalDist().inv_cdf(float(prob));zu=root_upper(1/(1-prob)) if prob>F(1,2) else F(0)
    G=data['gp'];alpha,tau=q(G['sigma_f_squared']),q(G['sigma_squared']);assert min(alpha,tau)>0
    mean_bound=root_upper(alpha*sum(x*x for x in vector(G['g'][0]))/tau)
    X=np.asarray(G['a'],dtype=float).T;y=np.asarray(G['g'][0],dtype=float)
    length=np.asarray(G['L'],dtype=float);np.linalg.cholesky(length);inverse=np.linalg.inv(length)
    kernel=lambda dx:float(alpha)*np.exp(-np.einsum('...i,ij,...j->...',dx,inverse,dx)/2)
    gram=kernel(X[:,None,:]-X[None,:,:])+float(tau)*np.eye(len(X))
    beta=np.linalg.solve(gram,y)
    history=data['initial']['velocity_history']
    hv={r['sample_index']-k:q(r['hv_velocity']) for r in history}
    last={r['sample_index']-k:q(r['last_av_velocity']) for r in history}
    assert set(last)==set(hv)==set(range(-4,0))
    lead,arx=vector(data['arx']['b']),vector(data['arx']['c'])
    c=data['initial']['current']
    p,v=vector(c['av_positions']),vector(c['av_velocities'])
    nominal=q(c['hv_position']);hm,hv_var=float(nominal),0.
    near=lambda x,y:math.isclose(float(x),float(y),abs_tol=1e-10,rel_tol=1e-11)
    match=lambda xs,ys:len(xs)==len(ys) and all(near(x,y) for x,y in zip(xs,ys))
    cost=F(0)
    for t,r in enumerate(sol['stages']):
        assert len(v)==len(p)==m and r['time']==k+t
        assert match(v,r['av_velocities']) and match(p,r['av_positions'])
        assert r['v']==r['av_velocities'] and r['p']==r['av_positions']
        assert all(lo<=x<=hi for x in v) and all(a-b>=safety for a,b in zip(p,p[1:]))
        # The same independent Chebyshev lower bound as in verify_solution.
        assert p[-1]-nominal-t*h*mean_bound-safety-zu*root_upper(t*h*h*alpha)>=0
        assert near(r['hv_position_mean'],hm) and near(r['hv_position_variance'],hv_var)
        assert near(r['safety_slack'],float(p[-1]-safety)-hm-z*math.sqrt(hv_var))
        if t:cost+=A*(v[0]-target[t-1])**2+B*sum((x-y)**2 for x,y in zip(v,v[1:]))
        if t==n:break
        u=vector(r['av_accelerations'])
        assert r['u']==r['av_accelerations'] and len(u)==m and all(al<=x<=ah for x in u)
        cost+=R*sum(x*x for x in u)
        last[t]=v[-1]
        hv[t]=sum(lead[i-1]*last[t-i]-arx[i-1]*hv[t-i] for i in range(1,5))
        if t==0:assert hv[t]==q(c['hv_velocity'])
        assert near(hv[t],r['hv_nominal_velocity'])
        query=sol['posterior'][t];pair=[hv[t-1],last[t-1]]
        assert query['time']==k+t and match(pair,query['x'])
        cross=kernel(X-np.asarray(pair,dtype=float))
        mu=float(cross@beta);var=float(alpha)-float(cross@np.linalg.solve(gram,cross))
        assert 0<=var<=float(alpha)*(1+1e-11) and near(mu,query['mean']) and near(var,query['variance'])
        nominal+=h*hv[t];hm+=float(h)*(float(hv[t])+mu);hv_var+=float(h*h)*var
        p,v=[x+h*y for x,y in zip(p,v)],[x+h*y for x,y in zip(v,u)]
    assert near(cost,sol['objective_value'])
    return dict(passed=None,feasibility_passed=True,objective=float(cost),objective_exact=str(cost),
                optimality_passed=None,reason='Control primal replay and GP checks passed; no exact stationarity certificate')


def check(instance_path,solution_path):
    try:
        if not __debug__:
            raise RuntimeError("Use the checker with assertions enabled")
        instance,solution=Path(instance_path),Path(solution_path)
        sol=json.loads(solution.read_bytes())
        raw=instance.read_bytes();data=json.loads(raw)
        if (data.get('control_encoding')!='dyadic_platoon_v1' and sol.get('stages')
                and 'av_accelerations' in sol['stages'][0] and 'acceleration' not in sol['stages'][0]):
            return check_controls(data,sol,raw)
        return verify(raw,sol)
    except Exception as exc:
        return dict(passed=False,error=f"{type(exc).__name__}: {exc}")
