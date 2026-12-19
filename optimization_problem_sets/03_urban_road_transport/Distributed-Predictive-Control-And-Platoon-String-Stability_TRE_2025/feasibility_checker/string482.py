"""P0482 registered large-instance feasibility checks."""

import numpy as np

DT=1/16

E=65536

SD=128*E

def pattern():
    pulse=np.repeat([1,-1,-1,1],8).astype(np.int64);v=np.r_[0,np.cumsum(pulse)];p=np.r_[0,np.cumsum(v[:-1])]
    if v[-1] or p[-1]:raise ValueError('Reference segments fail to join')
    return pulse,p[:-1],v[:-1]

def forecasts(d,a):
    pulse,pp,vv=pattern();amp=a['assumed_block_accel128'].astype('i8')
    # Published assumed states expressed in a frame travelling at the base speed.
    # One position tick is 1/32768 m and one speed tick is 1/2048 m/s.
    t=lambda factor:np.vstack([(amp[:,None,:]*factor[None,:,None]).reshape(-1,3),np.zeros((1,3),np.int64)])
    p=t(pp);v=t(vv);e=2*(p[:,1]-p[:,0])+32*v[:,1]
    sf=32*e+int(a['history256'][1])*(32*E//256)+np.cumsum(e)
    sf[-1]=0  # communicated terminal extension of the upstream sliding trajectory
    return p,v,sf

def tube(d,a):
    w=d['disturbance_radius'];dt=d['dt'];A=np.array([[1,dt],[0,1]]);B=np.array([0,dt]);K=np.array(d['feedback'])
    Ac=A+np.outer(B,K);G=np.stack([B*w,Ac@B*w],axis=1)
    if not np.array_equal(Ac@Ac,np.zeros((2,2))):raise ValueError('Tube certificate is not RPI')
    # Minkowski interval support for both actual input tightening terms and state widths.
    limit=float(a['actual_input_half']-abs(K@G).sum()-abs(d['kd'])*w)
    xmax=float(a['actual_position_pad']-abs(G[0]).sum());vmax=float(a['actual_speed_half']-abs(G[1]).sum())
    return G,limit,xmax,vmax

def verify(d,a,sol):
    u=np.asarray(sol['controls'],float);T=d['stages']
    if u.shape!=(T,) or not np.isfinite(u).all():return dict(passed=False,objective=0)
    pp,vv,sf=forecasts(d,a);v=np.r_[0,np.cumsum(u)*DT];p=np.r_[0,np.cumsum(v[:-1])*DT]
    e=p+1.5*v-(pp[:,0]+pp[:,1])/E;s=.75*sf/(32*E)-e-a['history256'][0]/256-np.cumsum(e)/32
    _,um,pm,vm=tube(d,a);road=p+np.arange(T+1)*d['base_speed']*DT
    diff=v[:-1]-vv[:-1,2]/2048;obj=.5*abs(s[:-1]).sum()+.125*abs(u).sum()+np.hypot(p[:-1]-pp[:-1,2]/32768+.5*diff,2*diff).sum()
    err=max(0.,abs(s[-1]),abs(u).max()-um,abs(v).max()-vm,-pm-road.min(),road.max()-T*d['base_speed']*DT-pm)
    return dict(passed=bool(err<2e-5),objective=float(obj),terminal_sliding_error=float(s[-1]),maximum_violation=float(err))
