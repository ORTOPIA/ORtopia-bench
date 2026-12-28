import json
"""Independently check a submitted solution against a public instance."""
from pathlib import Path
from verify_solution import verify


def grid_parameters(case):
    from fractions import Fraction as Q
    import numpy as np
    n=case['PH']+1;data=case['stages'];pos,speed=case['x_obs'];tau=case['tau_min'];jam=case['s_jam'];g=case['gamma4'];k=case['k'];static=case['static_joint']
    if n!=data['count'] or n<=1 or n>2000000 or data['encoding']!='advancing_lead_vehicle_moments' or data['raw_and_headway_offsets']!=[[-1,-1],[-1,1],[1,-1],[1,1]] or data['raw_and_headway_weights']!=[1]*4:raise ValueError('forecast encoding')
    mu=tuple(sum(row[j] for row in static['rows'])//8 for j in range(4))
    expected=[[v+(2*sg if j==i else 0) for j,v in enumerate(mu)] for i in range(4) for sg in (-1,1)]
    if static['rows']!=expected or static['weights']!=[1]*8 or static['coordinates']!=['l0','v0','lc','vc'] or static['normalization']!='weighted_population' or list(mu[:2])!=data['first_lead_mean'] or case['joint_support']!='R4':raise ValueError('covariance or support')
    if (Q(case['gamma1']),Q(case['gamma2']),case['gamma3'],g,tau,jam)!=(Q(1,2),Q(1,2),2**22,2**22,1,2) or (Q(case['delta_t']),Q(case['u_min']),Q(case['u_max']))!=(Q(1,1024),Q(-1,256),Q(1,256)):raise ValueError('unsupported time/moment bounds')
    if min(pos,speed)<=0 or data['lead_position_slope']!=speed or mu[0]-jam-1<=pos+tau*speed or speed>=case['v_limit'] or not (4*g>9*sum(v*v for v in mu)):raise ValueError('lead clearance or ellipsoid containment')
    # The first ellipsoid centered at mu/2 is contained in the second
    # centered at 2mu: their center distance is (3/2)||mu|| and its radius
    # is at most sqrt(g). The larger ball has radius 2sqrt(gamma3).
    return n,mu,g,pos,speed,tau,jam


def exact_driving_bound(case):
    from fractions import Fraction as Q
    from math import isqrt
    n,mu,g,pos,speed,tau,jam=grid_parameters(case)
    D=2*256*1024**2;resolution=2**16;lo=hi=0;squares=sum(v*v for v in mu);trace=4*g-squares;red=case['red_interval'];wmu=(mu[0]+mu[2],tau*mu[0]+mu[1]+mu[3])
    for j in range(n):
        # Position and velocity on the lower-acceleration trajectory share
        # denominator D. Integer signs verify both directional derivatives.
        p=pos*D+speed*j*(D//1024)-j*j;v=speed*D-j*(D//(256*1024))
        lead=mu[0]*D+speed*j*(D//1024);red_now=red[0]<=case['k']+j<=red[1]
        if p+tau*v>lead-(jam+1)*D or red_now and p>lead-(jam+1)*D or v>case['v_limit']*D:raise ValueError('driving risk constraint violated')
        d=(mu[0]*D-2*(p+tau*v),mu[1]*D-2*v,mu[2]*D-2*p,mu[3]*D-2*v)
        md=sum(a*b for a,b in zip(mu,d));norm=4*g*sum(a*a for a in d)-3*md*md
        for u,w in zip((d[0]+d[2],tau*d[0]+d[1]+d[3]),wmu):
            slope=4*g*u-3*w*md
            if norm<=0 or slope>=0 or slope*slope<=w*w*norm:raise ValueError('stage support fails to certify positive state derivatives')
        value=isqrt(norm*resolution**2);base=(2*D*trace+md)*resolution
        lo+=base+value;hi+=base+value+(value*value!=norm*resolution**2)
    den=2*D*resolution;return Q(lo,den),Q(hi,den)


def verify_grid(case,res):
    from fractions import Fraction as Q
    from math import isqrt,isfinite
    if res.get('instance_id',case['instance_id'])!=case['instance_id']:raise ValueError('incorrect case')
    n,mu,g,x0,v0,tau,jam=grid_parameters(case);var=res.get('variables',res);low=Q(case['u_min']);high=Q(case['u_max']);dt=Q(case['delta_t'])
    if 'u' not in var and var.get('free_control_indices_zero_based')==[]:
        lo_idx=var['lower_bound_control_indices_zero_based']
        hi_idx=var['upper_bound_control_indices_zero_based']
        if (not isinstance(lo_idx,list) or not isinstance(hi_idx,list)
            or len(lo_idx)+len(hi_idx)!=n-1
            or any(type(j)!=int for j in lo_idx+hi_idx)
            or sorted(lo_idx+hi_idx)!=list(range(n-1))
            or var.get('stages',n)!=n or var.get('encoding')=='constant_acceleration_runs'):
            raise ValueError('Bound indices must partition the nonterminal controls')
        raw=[None]*n
        for j in lo_idx:raw[j]=low
        for j in hi_idx:raw[j]=high
        raw[-1]=var['terminal_control']
    else:raw=var['u']
    if var.get('encoding')=='constant_acceleration_runs':
        runs=[(count,Q(a)) for count,a in raw]
    else:runs=[(1,Q(a)) for a in raw]
    if any(type(count)!=int or count<1 or not low<=a<=high for count,a in runs) or sum(count for count,_ in runs)!=n:raise ValueError('control domain or horizon')
    # All nonterminal accelerations have a strictly positive directional
    # derivative. The terminal acceleration leaves the printed horizon free.
    num=0;optimal=True
    for count,a in runs:
        if num<n-1 and a!=low:optimal=False
        num+=count
    if optimal:bounds=exact_driving_bound(case)
    else:
        if res.get('status')=='OPTIMAL':raise ValueError('strict source directional derivative improves this trajectory')
        p=Q(x0);v=Q(v0);j=0;a0=Q(0);a1=Q(0);scale=2**44
        for count,acc in runs:
            for _ in range(count):
                lead=mu[0]+v0*j*dt;red=case['red_interval'][0]<=case['k']+j<=case['red_interval'][1]
                if v>case['v_limit'] or p+tau*v>lead-jam-1 or red and p>lead-jam-1:raise ValueError('traffic constraint')
                d=[mu[0]-2*(p+tau*v),mu[1]-2*v,mu[2]-2*p,mu[3]-2*v];md=sum(z*w for z,w in zip(mu,d));r=g*sum(z*z for z in d)-Q(3,4)*md**2
                sq=isqrt((r.numerator*scale**2)//r.denominator);base=4*g-sum(z*z for z in mu)+md/2
                a0+=base+Q(sq,scale);a1+=base+Q(sq+(sq*sq*r.denominator!=r.numerator*scale**2),scale)
                p+=dt*v+dt**2*acc/2;v+=dt*acc;j+=1
        bounds=(a0,a1)
    if 'objective_bounds' in res:
        lo,hi=map(Q,res['objective_bounds'])
        if not (lo<=bounds[0]<=bounds[1]<=hi) or hi-lo>Q(1,100):raise ValueError('incorrect objective enclosure')
    if 'objective_value' in res:
        f=float(res['objective_value'])
        if not isfinite(f) or abs(f-float(sum(bounds)/2))>max(1e-8,abs(f)*3e-15):raise ValueError('incorrect objective')
    return dict(passed=True,original_objective_bounds=list(map(str,bounds)),stages=n,exact_control_optimum=optimal)


def check(instance_path, solution_path):
    case=json.loads(Path(instance_path).read_bytes());res=json.loads(Path(solution_path).read_bytes())
    if case.get('layout')=='one_car_signal_grid':return verify_grid(case,res)
    try:
        if not __debug__:
            raise RuntimeError("Use the checker with assertions enabled")
        instance,solution=Path(instance_path),Path(solution_path)
        return verify(instance, solution)
    except Exception as exc:
        return dict(passed=False,error=f"{type(exc).__name__}: {exc}")
