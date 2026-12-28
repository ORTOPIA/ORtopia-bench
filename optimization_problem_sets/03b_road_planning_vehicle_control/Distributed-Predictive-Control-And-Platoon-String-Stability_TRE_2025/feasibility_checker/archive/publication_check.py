"""Replay each control window, its rational global bounds, physical controls and messages."""
import json
from fractions import Fraction
from pathlib import Path
from check_rolling18 import verify_case

from fractions import Fraction as F


def fleet_constants(d):
    f=lambda key:F(str(d[key]))
    dt,h,l,ki,beta=map(f,('dt','h','l','ki','beta'))
    p,v=map(F,d['nominal_state'])
    lead,speed=map(F,d['finite_test_drive']['leader_origin'])
    if speed!=v or lead!=p+l+h*v or d['history'] or d['edges']!=[[0,1]] or d['K']!=[-2,-3]:
        raise ValueError('Invalid cruise reference or feedback topology')
    if d['disturbance']!=[0,0] or d['tube']['generators']!=[[1,-1],[1,-2]] or min(dt,h,l,ki,beta,v)<=0:
        raise ValueError('Invalid sampled plant or tube')
    w1,w2=map(F,d['tube']['half_widths'])
    if min(w1,w2)<=0:raise ValueError('Nonpositive tube width')
    pbox,vbox=[[F(x) for x in row] for row in d['actual_state_bounds']]
    lo,hi=map(F,d['actual_input'])
    horizon=d['H']
    if type(horizon) is not int or horizon<2 or d['finite_test_drive']['steps']!=horizon:raise ValueError('Invalid drive horizon')
    if not (pbox[0]+w1+w2<=p<=p+2*horizon*dt*v<=pbox[1]-w1-w2 and vbox[0]+w1+2*w2<=v<=vbox[1]-w1-2*w2):
        raise ValueError('Cruise exits tightened state bounds')
    for a in (-w1,w1):
        for b in (-w2,w2):
            ep,ev=a+b,-a-2*b
            fb=-2*ep-3*ev
            for u in (lo+w1+4*w2,hi-w1-4*w2):
                dp=ep+dt*ev+dt*dt*(fb+u)/2
                dv=ev+dt*fb
                if abs(2*dp+dv)>w1 or abs(dp+dv)>w2:raise ValueError('Tube not invariant')
    if not lo+w1+4*w2<0<hi-w1-4*w2:raise ValueError('Input interior is empty')
    ap,av=map(F,d['actual_state']);ep,ev=ap-p,av-v
    if abs(2*ep+ev)>w1 or abs(ep+ev)>w2:raise ValueError('Initial measured state outside tube')
    if f('Q')<=0 or f('R')<=0:raise ValueError('Weights must be positive')
    if d['own_assumed_state']!={'motion':'constant_velocity','origin':d['nominal_state']} or d['neighbor_assumed_slide']!=0:
        raise ValueError('Invalid broadcast prediction')
    return dt,h,l,ki,beta,p,v,w1,w2,pbox,vbox,(lo,hi),ep,ev


def check_cruise(d,s):
    import numpy as np
    dt,_,_,_,_,p,v,w1,w2,_,_,_,ep,ev=fleet_constants(d)
    H=d['H']
    if 'results' in s and 'nominal_controls' not in s:
        # Explicit cruise trace. Every horizon is supplied, and every first
        # action is checked against the measured state before propagation.
        if (s['instance_id']!=d['metadata']['instance_id'] or s['steps']!=H
                or len(s['results'])!=H or F(s['objective'])!=0):raise ValueError('Drive length or cruise value')
        for t,row in enumerate(s['results']):
            feedback=-2*ep-3*ev
            if (row['t']!=t or len(row['u'])!=H or any(type(y)!=int or y!=0 for y in row['u'])
                    or any(F(row[k]) for k in ('u0','u_v','L','U'))
                    or list(map(F,row['nominal']))!=[p,v] or list(map(F,row['actual']))!=[p+ep,v+ev]
                    or F(row['u_act'])!=feedback or abs(2*ep+ev)>w1 or abs(ep+ev)>w2):
                raise ValueError(f'Cruise trace mismatch at step {t}')
            p+=dt*v
            ep,ev=ep+dt*ev+dt*dt*feedback/2,ev+dt*feedback
        msg=s['terminal_own_message']
        if (list(map(F,s['actual_final']))!=[p+ep,v+ev] or list(map(F,s['nominal_final']))!=[p,v]
                or len(msg['x'])!=H+1 or any(list(map(F,x))!=[p+j*dt*v,v] for j,x in enumerate(msg['x']))
                or list(map(F,msg['u']))!=[0]*H or list(map(F,msg['s']))!=[0]*(H+1)):
            raise ValueError('Closing trajectory or terminal broadcast mismatch')
        return dict(passed=True,feasibility_passed=True,certified_windows=H,
                    feasible_upper=0,universal_lower=0,optimality_passed=True,objective=0)
    if s['instance_id']!=d['metadata']['instance_id'] or s['status']!='finite_closed_loop_with_certified_local_optima' or s['steps']!=H:
        raise ValueError('Unexpected instance or drive length')
    if s['nominal_controls']!={'repeat':0,'count':H} or s['objective_per_window']!=0 or s['realized_control']!='K applied to the current measured-minus-nominal state at every sample':
        raise ValueError('Incorrect controls or stage costs')
    m=s['measured_first_window']
    expected=(11*H+5,11*H+7,H,2)
    if m.get('kind')=='actual_control_only_bound':
        if (m['source_columns'],m['source_linear'],m['source_quadratic'])!=(11*H+5,11*H+6,H):raise ValueError('source MPC cone dimensions')
        expected=(H,0,0,2)
    if (m['variables'],m['linear'],m['quadratic'],m['status'])!=expected or not abs(m['objective'])<=1e-9:
        raise ValueError('Incorrect underlying conic model size or result')
    # Predict in the moving frame. Every original control, sliding and tracking
    # residual is zero. Hence every stage realizes the global lower bound zero.
    a=np.array([[float(1-dt*dt),float(dt-3*dt*dt/2)],[-2*float(dt),float(1-3*dt)]])
    ed=np.linalg.matrix_power(a,H)@np.array([float(ep),float(ev)])
    endpoint=[float(p+H*dt*v)+ed[0],float(v)+ed[1]]
    if not np.allclose(s['closing_state'],endpoint,rtol=0,atol=1e-9):raise ValueError('Incorrect terminal measured state')
    return dict(passed=True,certified_windows=H,universal_lower=0,feasible_upper=0,physical_feedback_initial=str(-2*ep-3*ev))


def explicit_windows(d,s):
    # The supplied rational primal arrays are authoritative only when their
    # numeric renderings match every reported control, state and message.
    from check_rolling18 import vector_match,near,dot
    H=d['H'];drive=d['finite_test_drive'];leaders=[list(map(F,x)) for x in drive['leader_assumed_state']]
    assert d['metadata']['instance_id']==s['instance_id'] and H==s['steps']==len(s['results'])==drive['steps']
    assert len(leaders)==2*H+1 and d['K']==[-2,-3] and d['disturbance']==[0,0]
    assert not d['history'] and d['neighbor_assumed_slide']==[0]*(H+1)
    assert d['tube']['generators']==[[1,-1],[1,-2]]
    dt,h,L,ki=map(F,(d['dt'],d['h'],d['l'],d['ki']))
    w1,w2=map(F,d['tube']['half_widths'])
    box=[list(map(F,b)) for b in d['actual_state_bounds']]
    lo,hi=map(F,d['actual_input']);tight=w1+4*w2
    for a in (-w1,w1):
        for b in (-w2,w2):
            ep,ev=a+b,-a-2*b
            feedback=-2*ep-3*ev
            for u0 in (lo+tight,hi-tight):
                dp=ep+dt*ev+dt*dt*(u0+feedback)/2;dv=ev+dt*feedback
                assert abs(2*dp+dv)<=w1 and abs(dp+dv)<=w2
    nominal=list(map(F,d['nominal_state']));actual=list(map(F,d['actual_state']))
    own=[list(map(F,r)) for r in d['own_assumed_state']]
    history=F(0)
    import math
    factor=[list(map(F,a)) for a in d['norm_factor']]
    assert len(factor)==2 and all(len(a)==2 for a in factor)
    assert all(sum(factor[k][i]*factor[k][j] for k in range(2))==F(d['F'][i][j]) for i in range(2) for j in range(2))
    prices={};bounds={};Q,R=F(d['Q']),F(d['R'])
    def upper_sqrt(y):
        scale=10**35
        r=math.isqrt(y.numerator*scale**2//y.denominator)
        return F(r+int(r*r*y.denominator!=y.numerator*scale**2),scale)

    def physical():
        ep,ev=[a-b for a,b in zip(actual,nominal)]
        assert abs(2*ep+ev)<=w1 and abs(ep+ev)<=w2
        assert all(low<=v<=high for v,(low,high) in zip(actual,box))
    for t,row in enumerate(s['results']):
        assert row['t']==t
        physical();vector_match(nominal,row['nominal_state']);vector_match(actual,row['actual_state'])
        u=list(map(F,row['certificate']['primal_u']))
        assert len(u)==H and all(lo+tight<=y<=hi-tight for y in u)
        vector_match(u,row['u'])
        x=[nominal];err=[];sl=[]
        for j in range(H+1):
            p,v=x[j]
            assert box[0][0]+w1+w2<=p<=box[0][1]-w1-w2
            assert box[1][0]+w1+2*w2<=v<=box[1][1]-w1-2*w2
            err.append(p-leaders[t+j][0]+L+h*v)
            sl.append(err[-1]+ki*dt*(history+sum(err)))
            if j<H:x.append([p+dt*v,v+dt*u[j]])
        assert sl[-1]==0
        diff=[[a-b for a,b in zip(x[j],own[j])] for j in range(H)]
        features=[[dot(w,v) for w in factor] for v in diff]
        cost=sum(upper_sqrt(Q*sl[j]**2)+upper_sqrt(R*u[j]**2)
                 +upper_sqrt(dot(features[j],features[j])) for j in range(H))
        prices[str(t+1)]=str(cost)
        near(cost,row['J'])
        # Affine support of every stage norm and the terminal equality
        # gives a valid lower bound throughout this very same window.
        cert=row['certificate']
        if all(key in cert for key in ('dual_u','dual_S','dual_norm','terminal_multiplier')):
            du=list(map(F,cert['dual_u']));ds=list(map(F,cert['dual_S']))
            normals=[list(map(F,z)) for z in cert['dual_norm']]
            if (len(du)==len(ds)==len(normals)==H and all(y*y<=R for y in du)
                    and all(y*y<=Q for y in ds) and all(len(z)==2 and dot(z,z)<=1 for z in normals)):
                lower=dot(du,u)-dot(ds,sl[:-1])+sum(dot(g,v) for g,v in zip(normals,features))
                for i in range(H):
                    dp=dv=acc=F(0);grad=du[i]
                    for j in range(H+1):
                        de=dp+h*dv;acc+=de
                        deriv=de+ki*dt*acc
                        if j==H:
                            grad-=F(cert['terminal_multiplier'])*deriv
                            break
                        grad+=dot(normals[j],[dot(w,(dp,dv)) for w in factor])-ds[j]*deriv
                        dp,dv=dp+dt*dv,dv+(dt if i==j else 0)
                    lower+=min(grad*(bound-u[i]) for bound in (lo+tight,hi-tight))
                assert lower<=cost
                bounds[str(t+1)]=str(lower)
        vector_match(x,row['x']);vector_match(err,row['e'])
        vector_match(sl,row['s']);vector_match([-v for v in sl],row['S'])
        ac=u[0]+dot(d['K'],[a-b for a,b in zip(actual,nominal)])
        near(ac,row['u_act']);assert lo<=ac<=hi
        p,v=own[-1];lead=leaders[t+H]
        virt=(lead[1]-v-ki*(p-lead[0]+L+h*v))/h
        near(virt,row['u_v'])
        history+=err[0]
        actual=[actual[0]+dt*actual[1]+dt*dt*ac/2,actual[1]+dt*ac]
        nominal=x[1];own=x[1:]+[[p+dt*v,v+dt*virt]]
    physical()
    vector_match(actual,s['actual_final']);vector_match(nominal,s['nominal_final'])
    msg=s['terminal_own_message']
    vector_match(own,msg['x']);vector_match(u[1:]+[virt],msg['u']);vector_match(sl[1:]+[0],msg['s'])
    gaps=[float((F(prices[i])-F(v))/(1+abs(F(prices[i])))) for i,v in bounds.items()]
    certified=len(gaps)==H and max(gaps)<=1e-5
    return dict(passed=True if certified else None,feasibility_passed=True,optimality_passed=None,steps=H,
                verified_components=prices,paired_component_targets=bounds,
                maximum_certified_relative_gap=max(gaps) if gaps else None,
                verification_scope='Window costs and independent affine lower bounds along the submitted drive')


def check(instance_path,solution_path):
    d=json.loads(Path(instance_path).read_bytes())
    s=json.loads(Path(solution_path).read_bytes())
    if d.get('trajectory_encoding')=='constant_speed_tube_v1':
        report = check_cruise(d,s)
        report['verified_components'] = {'windows': report['certified_windows'],
                                         'value_per_window': report['feasible_upper']}
        return report
    if s.get('results') and 'local_solution' not in s['results'][0] and 'certificate' in s['results'][0]:
        return explicit_windows(d,s)
    if s['status']!='finite_closed_loop_with_certified_local_optima':
        raise ValueError('Incorrect finite controller scope')
    proof=verify_case(d,s,3600)
    claims=s['objective']['per_window_lower_upper']
    if len(claims)!=len(proof['certificates']):
        raise ValueError('Missing per-window bound')
    for a,b in zip(claims,proof['certificates']):
        lo,hi=Fraction(a['universal_lower']),Fraction(a['feasible_upper'])
        if (lo>Fraction(b['universal_lower']) or hi<Fraction(b['feasible_upper'])
                or hi-lo>Fraction(1,100000)*(1+abs(hi))
                or abs(float((hi-lo)/(1+abs(hi)))-a['relative_gap'])>1e-13):
            raise ValueError('Primal or dual bound is unsupported')
    # Later states depend on earlier control actions. The applicable lower
    # bounds are the ones proved along this same trajectory.
    costs = {str(i): row['feasible_upper'] for i,row in enumerate(proof['certificates'], 1)}
    bounds = {str(i): row['universal_lower'] for i,row in enumerate(proof['certificates'], 1)}
    return {'passed': True, 'steps': proof['checked_samples'],
            'maximum_certified_relative_gap': proof['maximum_certified_relative_gap'],
            'verified_components': costs, 'paired_component_targets': bounds}
